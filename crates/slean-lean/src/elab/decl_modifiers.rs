//! Port of Lean v4.36.0's `src/Lean/Elab/DeclModifiers.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): declaration modifiers. The `[Monad m] …`-generic elaborators
//! (`checkNotAlreadyDeclared`, `elabVisibility`, `elabModifiers`, `applyVisibility`, `mkDeclName`,
//! `checkIfShadowingStructureField`, `expandOptDocComment?`) stay compiled; `mkDeclName` and its
//! callees at `TermElabM` (what `expandDeclId` specializes) are here.

use crate::m;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::NameView;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::attributes::Attribute;
use lean_types::lean::elab::decl_modifiers::{
    ComputeKind, Modifiers, ModifiersApi, RecKind, Visibility,
};
use lean_types::lean::environment::{
    EnvironmentHeaderApi as _, LeanEnvironment, LeanEnvironmentApi as _,
};
use lean_types::prelude::*;

/// `Visibility.isPrivate v`.
#[lean_obj::lean_export("Lean.Elab.Visibility.isPrivate", boxed, repr(x0 = u8))]
pub fn visibility_is_private(v: Visibility) -> bool {
    v == Visibility::Private
}

/// `Visibility.isPublic v`.
#[lean_obj::lean_export("Lean.Elab.Visibility.isPublic", boxed, repr(x0 = u8))]
pub fn visibility_is_public(v: Visibility) -> bool {
    v == Visibility::Public
}

/// `Visibility.isInferredPublic env v`: whether `v` reads as `public` in `env` (outside a
/// `module`, or while exporting, everything not `private` is).
#[lean_obj::lean_export("Lean.Elab.Visibility.isInferredPublic", boxed, repr(x1 = u8))]
pub fn visibility_is_inferred_public(env: &LeanEnvironment, v: Visibility) -> bool {
    if env.is_exporting() || !crate::env::environment::header(env).is_module() {
        !visibility_is_private(v)
    } else {
        visibility_is_public(v)
    }
}

/// The derived `BEq ComputeKind`.
pub fn compute_kind_beq(a: ComputeKind, b: ComputeKind) -> bool {
    a == b
}

/// `Modifiers.isPrivate m`.
#[lean_obj::lean_export("Lean.Elab.Modifiers.isPrivate", boxed)]
pub fn modifiers_is_private(m: &Modifiers) -> bool {
    visibility_is_private(m.visibility())
}

/// `Modifiers.isPublic m`.
#[lean_obj::lean_export("Lean.Elab.Modifiers.isPublic", boxed)]
pub fn modifiers_is_public(m: &Modifiers) -> bool {
    visibility_is_public(m.visibility())
}

/// `Modifiers.isInferredPublic env m`.
#[lean_obj::lean_export("Lean.Elab.Modifiers.isInferredPublic", boxed)]
pub fn modifiers_is_inferred_public(env: &LeanEnvironment, m: &Modifiers) -> bool {
    visibility_is_inferred_public(env, m.visibility())
}

/// `Modifiers.isPartial m`.
#[lean_obj::lean_export("Lean.Elab.Modifiers.isPartial", boxed)]
pub fn modifiers_is_partial(m: &Modifiers) -> bool {
    m.rec_kind() == RecKind::Partial
}

/// `Modifiers.isNonrec m`.
#[lean_obj::lean_export("Lean.Elab.Modifiers.isNonrec", boxed)]
pub fn modifiers_is_nonrec(m: &Modifiers) -> bool {
    m.rec_kind() == RecKind::Nonrec
}

/// `Modifiers.isMeta m`.
#[lean_obj::lean_export("Lean.Elab.Modifiers.isMeta", boxed)]
pub fn modifiers_is_meta(m: &Modifiers) -> bool {
    m.compute_kind() == ComputeKind::Meta
}

/// `Modifiers.isNoncomputable m`.
#[lean_obj::lean_export("Lean.Elab.Modifiers.isNoncomputable", boxed)]
pub fn modifiers_is_noncomputable(m: &Modifiers) -> bool {
    m.compute_kind() == ComputeKind::Noncomputable
}

/// `Modifiers.addAttr modifiers attr`: `attr` last.
#[lean_obj::lean_export("Lean.Elab.Modifiers.addAttr")]
pub fn modifiers_add_attr(modifiers: Modifiers, attr: Attribute) -> Modifiers {
    let attrs = modifiers.attrs().clone().push(attr);
    modifiers.with_attrs(attrs)
}

/// `Modifiers.addFirstAttr modifiers attr`: `attr` first.
#[lean_obj::lean_export("Lean.Elab.Modifiers.addFirstAttr")]
pub fn modifiers_add_first_attr(modifiers: Modifiers, attr: Attribute) -> Modifiers {
    let mut v = vec![attr];
    v.extend(modifiers.attrs().iter().cloned());
    modifiers.with_attrs(LArray::from_vec(v))
}

/// Applies Lean predicate `p` to `attr`.
fn holds(p: &Obj, attr: &Attribute) -> bool {
    Closure::cast_ref(p).apply1(attr.clone().into_obj()).unbox() == Some(1)
}

/// `Modifiers.filterAttrs modifiers p`: the attributes satisfying `p`.
#[lean_obj::lean_export("Lean.Elab.Modifiers.filterAttrs")]
pub fn modifiers_filter_attrs(modifiers: Modifiers, p: Obj) -> Modifiers {
    let attrs = LArray::from_vec(
        modifiers
            .attrs()
            .iter()
            .filter(|a| holds(&p, a))
            .cloned()
            .collect(),
    );
    modifiers.with_attrs(attrs)
}

/// `Modifiers.anyAttr modifiers p`: whether an attribute satisfies `p`.
#[lean_obj::lean_export("Lean.Elab.Modifiers.anyAttr", boxed)]
pub fn modifiers_any_attr(modifiers: &Modifiers, p: Obj) -> bool {
    modifiers.attrs().iter().any(|a| holds(&p, a))
}

/// `expandDeclIdCore declId`: a declaration identifier's name and its universe parameter syntax
/// (a bare identifier has none).
#[lean_obj::lean_export("Lean.Elab.expandDeclIdCore", boxed)]
pub fn expand_decl_id_core(decl_id: &Syntax) -> Prod<Name, Syntax> {
    if slean_init::core_data::init::prelude::syntax_is_ident(decl_id) {
        Prod::new(
            slean_init::core_data::init::prelude::syntax_get_id(decl_id),
            slean_init::core_data::init::prelude::mk_null_node(LArray::new()),
        )
    } else {
        let id = slean_init::core_data::init::prelude::syntax_get_id(
            &slean_init::core_data::init::prelude::syntax_get_arg(decl_id, &Nat::from_u64(0)),
        );
        Prod::new(
            id,
            slean_init::core_data::init::prelude::syntax_get_arg(decl_id, &Nat::from_u64(1)),
        )
    }
}

/// `expandDeclId currNamespace currLevelNames declId modifiers`: the declaration's short and full
/// names, its universe parameters (the `universe`-declared ones with the `.{u, v}` ones in front,
/// none redeclared) and its doc string.
#[lean_obj::lean_export("Lean.Elab.expandDeclId", boxed)]
pub fn expand_decl_id(
    m: &mut lean_types::monad::TermM<'_>,
    curr_namespace: Name,
    curr_level_names: lean_types::List<Name>,
    decl_id: &Syntax,
    modifiers: &lean_types::lean::elab::decl_modifiers::Modifiers,
) -> core::result::Result<
    lean_types::lean::elab::decl_modifiers::ExpandDeclIdResult,
    lean_types::lean::exception::Exception,
> {
    use lean_types::lean::elab::decl_modifiers::{
        ExpandDeclIdResult, ExpandDeclIdResultApi as _, ModifiersApi as _,
    };
    use lean_types::{ListApi as _, ProdApi as _};
    let core = expand_decl_id_core(decl_id);
    let (short_name, opt_univ) = (core.fst().clone(), core.snd().clone());
    let level_names = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt_univ) {
        curr_level_names
    } else {
        let args = slean_init::core_data::init::prelude::syntax_get_args(
            &slean_init::core_data::init::prelude::syntax_get_arg(
                &opt_univ,
                &lean_obj::Nat::from_u64(1),
            ),
        );
        let mut level_names = curr_level_names;
        for id_stx in args.iter().step_by(2) {
            let id = slean_init::core_data::init::prelude::syntax_get_id(id_stx);
            if level_names
                .iter()
                .any(|n| lean_types::externs::init::prelude::name_beq(n, &id))
            {
                let msg = crate::elab::exception::already_declared_universe_level_msg(id);
                return crate::elab::term::term_elab_m::with_ref(m, id_stx, |m| {
                    crate::elab::term::term_elab_m::throw_error_spec(m, msg)
                        .map(|_| unreachable!("throwError returns no value"))
                });
            }
            level_names = lean_types::List::cons(id, level_names);
        }
        level_names
    };
    let (decl_name, short_name) = crate::elab::term::term_elab_m::with_ref(m, decl_id, |m| {
        mk_decl_name_term(m, curr_namespace, modifiers, short_name)
    })?;
    Ok(ExpandDeclIdResult::mk(
        short_name,
        decl_name,
        level_names,
        modifiers.doc_string_q().clone(),
    ))
}

/// The `toString` of `instToStringVisibility` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.instToStringVisibility._lam_0", boxed)]
pub fn inst_to_string_visibility_lam_0(v: u8) -> lean_obj::Obj {
    let s = match v {
        0 => "regular",
        1 => "private",
        _ => "public",
    };
    lean_obj::LString::new(s).into_obj()
}

/// `instToStringModifiers`'s rendering of a format (its `_lam_0`): `Format.pretty` at the default
/// width.
#[lean_obj::lean_export("Lean.Elab.instToStringModifiers._lam_0")]
pub fn inst_to_string_modifiers_lam_0(f: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    slean_init::core_data::init::data::format::basic::pretty(
        lean_types::init::data::format::basic::Format::from_obj(f),
        slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
        lean_obj::Nat::from_u64(0),
        lean_obj::Nat::from_u64(0),
    )
    .into_obj()
}

mod to_string_paps {
    lean_obj::import! {
        pub pap fn visibility() -> lean_obj::closure::Closure = "l_Lean_Elab_instToStringVisibility___lam__0___boxed" / 1;
        pub pap fn pretty() -> lean_obj::closure::Closure = "l_Lean_Elab_instToStringModifiers___lam__0" / 1;
        pub pap fn comp(a: lean_obj::Obj, b: lean_obj::Obj, c: lean_obj::Obj, f: lean_obj::Obj, g: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Function_comp" / 6;
    }
}

/// `instToStringVisibility : ToString Visibility`.
#[lean_obj::lean_export("Lean.Elab.instToStringVisibility", module = "Lean.Elab.DeclModifiers")]
pub fn inst_to_string_visibility() -> lean_obj::Obj {
    to_string_paps::visibility().into_obj()
}

/// `instToStringModifiers := ⟨toString ∘ format⟩`.
#[lean_obj::lean_export("Lean.Elab.instToStringModifiers", module = "Lean.Elab.DeclModifiers")]
pub fn inst_to_string_modifiers() -> lean_obj::Obj {
    let z = || lean_obj::Obj::boxed(0);
    let fmt = crate::lean_globals::lean::elab::decl_modifiers::INST_TO_FORMAT_MODIFIERS
        .get()
        .clone()
        .into_obj();
    to_string_paps::comp(z(), z(), z(), to_string_paps::pretty().into_obj(), fmt).into_obj()
}

fn fmt_text(s: &str) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    Format::text(lean_obj::LString::new(s))
}

fn fmt_app(
    a: lean_types::init::data::format::basic::Format,
    b: lean_types::init::data::format::basic::Format,
) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    Format::append(a, b)
}

/// `Format.bracket l f r := group (nest l.length (l ++ f ++ r))`.
fn fmt_bracket(
    l: &str,
    f: lean_types::init::data::format::basic::Format,
    r: &str,
) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let n = lean_obj::Int::from_i64(l.chars().count() as i64);
    Format::group(
        Format::nest(n, fmt_app(fmt_app(fmt_text(l), f), fmt_text(r))),
        lean_types::init::data::format::basic::FlattenBehavior::AllOrNone,
    )
}

/// `instToFormatModifiers`'s attribute formatter (its `_lam_0`, `format attr`): `@[local name stx]`.
#[lean_obj::lean_export("Lean.Elab.instToFormatModifiers._lam_0")]
pub fn inst_to_format_modifiers_lam_0(attr: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::attributes::AttributeKind;
    use lean_types::lean::elab::attributes::{Attribute, AttributeApi as _};
    let attr = Attribute::from_obj(attr);
    let kind = match attr.kind() {
        AttributeKind::Global => "",
        AttributeKind::Local => "local ",
        _ => "scoped ",
    };
    let name = slean_init::core_data::init::data::to_string::name::name_to_string(
        attr.name().clone(),
        true,
    );
    let stx = slean_init::core_data::init::data::format::basic::pretty(
        slean_init::core_data::init::data::format::syntax::syntax_format_stx(
            attr.stx().clone(),
            lean_types::Option::none(),
            false,
        ),
        slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
        lean_obj::Nat::from_u64(0),
        lean_obj::Nat::from_u64(0),
    );
    let f = fmt_app(
        fmt_app(fmt_text(kind), fmt_text(name.as_str())),
        fmt_text(stx.as_str()),
    );
    fmt_bracket("@[", f, "]").into_obj()
}

/// The `format` of `instToFormatModifiers` (its `_lam_1`, the attribute and format instances
/// fixed): the doc comment, keywords and attributes, comma-separated in braces.
#[lean_obj::lean_export("Lean.Elab.instToFormatModifiers._lam_1")]
pub fn inst_to_format_modifiers_lam_1(
    _attr_fmt: lean_obj::Obj,
    _fmt: lean_obj::Obj,
    m: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::elab::decl_modifiers::{
        ComputeKind, Modifiers, ModifiersApi as _, RecKind, Visibility,
    };
    let m = Modifiers::from_obj(m);
    let mut components: Vec<Format> = Vec::new();
    if let Some(doc) = m.doc_string_q().get() {
        let s = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
            lean_types::init::prelude::Syntax::from_obj(doc.clone().into_obj()),
            lean_types::Option::none(),
            false,
        );
        components.push(fmt_app(fmt_app(fmt_text("/--"), s), fmt_text("-/")));
    }
    match m.visibility() {
        Visibility::Private => components.push(fmt_text("private")),
        Visibility::Public => components.push(fmt_text("public")),
        _ => {}
    }
    if m.is_protected() {
        components.push(fmt_text("protected"));
    }
    match m.compute_kind() {
        ComputeKind::Regular => {}
        ComputeKind::Meta => components.push(fmt_text("meta")),
        _ => components.push(fmt_text("noncomputable")),
    }
    match m.rec_kind() {
        RecKind::Partial => components.push(fmt_text("partial")),
        RecKind::Nonrec => components.push(fmt_text("nonrec")),
        _ => {}
    }
    if m.is_unsafe() {
        components.push(fmt_text("unsafe"));
    }
    for a in m.attrs().iter() {
        components.push(Format::from_obj(inst_to_format_modifiers_lam_0(
            a.clone().into_obj(),
        )));
    }
    // `Format.joinSep components ("," ++ Format.line)`: left-nested, `nil` when empty.
    let sep = || fmt_app(fmt_text(","), Format::line());
    let mut it = components.into_iter();
    let joined = match it.next() {
        None => Format::nil(),
        Some(first) => it.fold(first, |acc, x| fmt_app(fmt_app(acc, sep()), x)),
    };
    fmt_bracket("{", joined, "}").into_obj()
}

mod to_format_paps {
    lean_obj::import! {
        pub pap fn attr() -> lean_obj::closure::Closure = "l_Lean_Elab_instToFormatModifiers___lam__0" / 1;
        pub pap fn format() -> lean_obj::closure::Closure = "l_Std_instToFormatFormat___lam__0___boxed" / 1;
        pub pap fn modifiers(attr: lean_obj::Obj, fmt: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_instToFormatModifiers___lam__1" / 3;
    }
}

/// `instToFormatModifiers : ToFormat Modifiers`.
#[lean_obj::lean_export("Lean.Elab.instToFormatModifiers", module = "Lean.Elab.DeclModifiers")]
pub fn inst_to_format_modifiers() -> lean_obj::Obj {
    to_format_paps::modifiers(
        to_format_paps::attr().into_obj(),
        to_format_paps::format().into_obj(),
    )
    .into_obj()
}

// ---------------------------------------------------------------------------------------------
// `mkDeclName` at `TermElabM` (as `expandDeclId` specializes it), with `checkIfShadowingStructureField`,
// `applyVisibility` and `checkNotAlreadyDeclared` at `TermElabM`.

type TermR<T> = core::result::Result<T, lean_types::lean::exception::Exception>;

/// `throwError msg` at `TermElabM`.
fn term_throw<T>(
    m: &mut lean_types::monad::TermM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> TermR<T> {
    crate::elab::term::term_elab_m::throw_error_spec(m, msg)?;
    unreachable!("throwError returned")
}

fn term_env(m: &lean_types::monad::TermM<'_>) -> LeanEnvironment {
    use crate::core::rt::core_m::CoreOps as _;
    m.inner().inner().env().clone()
}

/// `setEnv env` at `TermElabM` (`MetaM`'s `modifyEnv`: the caches reset).
fn term_set_env(m: &mut lean_types::monad::TermM<'_>, env: LeanEnvironment) {
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |_| env);
}

fn root_name() -> Name {
    slean_init::core_data::init::prelude::name_mk_simple(lean_obj::LString::new("_root_"))
}

/// `checkNotAlreadyDeclared declName` at `TermElabM`: no declaration, private or not, already has
/// the name (the environment read and set with exporting off for the check, as `withEnv`).
pub fn check_not_already_declared_term(
    m: &mut lean_types::monad::TermM<'_>,
    decl_name: &Name,
) -> TermR<()> {
    let env = crate::env::environment::set_exporting(term_env(m), false);
    // `withEnv env do …`.
    let saved = term_env(m);
    term_set_env(m, env.clone());
    let r = check_not_already_declared_body(m, &env, decl_name);
    term_set_env(m, saved);
    r
}

fn check_not_already_declared_body(
    m: &mut lean_types::monad::TermM<'_>,
    env: &LeanEnvironment,
    decl_name: &Name,
) -> TermR<()> {
    // `addInfo declName`: a term info leaf for the constant at the current reference.
    let add_info = |m: &mut lean_types::monad::TermM<'_>, n: &Name| -> TermR<()> {
        use lean_types::lean::core_m::ContextApi as _;
        let stx = m.inner().inner().ctx().r#ref().clone();
        crate::elab::info_tree::main::add_const_info(m.inner_mut().inner_mut(), &stx, n, None)
    };
    if crate::env::environment::contains(env.clone(), decl_name.clone(), true) {
        add_info(m, decl_name)?;
        return match crate::core::private_name::private_to_user_name_q(decl_name.clone()).get() {
            None => term_throw(
                m,
                m!(
                    "`",
                    crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), true),
                    "` has already been declared"
                ),
            ),
            Some(user) => term_throw(
                m,
                m!(
                    "private declaration `",
                    crate::data::vocab::message_format::of_const_name_port(user.clone(), true),
                    "` has already been declared"
                ),
            ),
        };
    }
    let reserved_user = crate::env::resolve_name::is_reserved_name(
        env.clone(),
        crate::core::private_name::private_to_user_name(decl_name.clone()),
    );
    if reserved_user || {
        let cur = term_env(m);
        crate::env::resolve_name::is_reserved_name(
            env.clone(),
            crate::core::modifiers::mk_private_name(&cur, decl_name.clone()),
        )
    } {
        return term_throw(
            m,
            m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` is a reserved name"
            ),
        );
    }
    let private = crate::core::modifiers::mk_private_name(env, decl_name.clone());
    if crate::env::environment::contains(env.clone(), private.clone(), true) {
        add_info(m, &private)?;
        return term_throw(
            m,
            m!(
                "a private declaration `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), true),
                "` has already been declared"
            ),
        );
    }
    if let Some(user) = crate::core::private_name::private_to_user_name_q(decl_name.clone()).get()
        && crate::env::environment::contains(env.clone(), user.clone(), true)
    {
        add_info(m, user)?;
        return term_throw(
            m,
            m!(
                "a non-private declaration `",
                crate::data::vocab::message_format::of_const_name_port(user.clone(), true),
                "` has already been declared"
            ),
        );
    }
    Ok(())
}

/// `applyVisibility modifiers declName` at `TermElabM`: the private name unless the visibility is
/// public here, checked not to be declared, registered as protected if so.
pub fn apply_visibility_term(
    m: &mut lean_types::monad::TermM<'_>,
    modifiers: &Modifiers,
    decl_name: Name,
) -> TermR<Name> {
    let mut decl_name = decl_name;
    if !visibility_is_inferred_public(&term_env(m), modifiers.visibility()) {
        decl_name = crate::core::modifiers::mk_private_name(&term_env(m), decl_name);
    }
    check_not_already_declared_term(m, &decl_name)?;
    if modifiers.is_protected() {
        let n = decl_name.clone();
        crate::elab::port_util::meta_modify_env(m.inner_mut(), |env| {
            crate::core::modifiers::add_protected(env, n)
        });
    }
    Ok(decl_name)
}

/// `checkIfShadowingStructureField declName` at `TermElabM`: a name `S.f` is refused when `S` is a
/// structure with a (flattened) field `f`.
pub fn check_if_shadowing_structure_field_term(
    m: &mut lean_types::monad::TermM<'_>,
    decl_name: &Name,
) -> TermR<()> {
    let NameView::Str { pre, .. } = decl_name.view() else {
        return Ok(());
    };
    if crate::env::structure::is_structure(term_env(m), pre.clone()) {
        let fields =
            crate::env::structure::get_structure_fields_flattened(term_env(m), pre.clone(), true);
        for field in fields.iter() {
            if lean_types::externs::init::prelude::name_beq(
                &slean_init::core_data::init::prelude::name_append(pre.clone(), field.clone()),
                decl_name,
            ) {
                return term_throw(
                    m,
                    m!(
                        "invalid declaration name `",
                        crate::data::vocab::message_format::of_const_name_port(
                            decl_name.clone(),
                            false
                        ),
                        "`, structure `",
                        crate::data::vocab::message::message_of_name(pre.clone()),
                        "` has field `",
                        crate::data::vocab::message::message_of_name(field.clone()),
                        "`"
                    ),
                );
            }
        }
    }
    Ok(())
}

/// `mkDeclName currNamespace modifiers shortName` at `TermElabM`: the full name (under the
/// current namespace, or from the root for `_root_.…`) with its visibility applied, and the
/// short name (prefixed by the namespace's last component when protected).
pub fn mk_decl_name_term(
    m: &mut lean_types::monad::TermM<'_>,
    curr_namespace: Name,
    modifiers: &Modifiers,
    short_name: Name,
) -> TermR<(Name, Name)> {
    use lean_types::init::prelude::MacroScopesViewApi as _;
    let mut short_name = short_name;
    let mut curr_namespace = curr_namespace;
    let view = slean_init::core_data::init::prelude::extract_macro_scopes(short_name.clone());
    let name = view.name().clone();
    let root = root_name();
    let is_root_name = crate::data::data::name::is_prefix_of(&root, &name);
    if lean_types::externs::init::prelude::name_beq(&name, &root) {
        return term_throw(
            m,
            m!(
                "invalid declaration name `_root_`, `_root_` is a prefix used to refer to the 'root' namespace"
            ),
        );
    }
    let decl_name = if is_root_name {
        let stripped = slean_init::core_data::init::meta::defs::name_replace_prefix(
            name.clone(),
            &root,
            &Name::anonymous(),
        );
        slean_init::core_data::init::prelude::macro_scopes_view_review(view.with_name(stripped))
    } else {
        slean_init::core_data::init::prelude::name_append(
            curr_namespace.clone(),
            short_name.clone(),
        )
    };
    if is_root_name {
        let NameView::Str { pre: p, str: s } = name.view() else {
            return term_throw(
                m,
                m!(
                    "invalid declaration name `",
                    crate::data::vocab::message::message_of_name(name.clone()),
                    "`"
                ),
            );
        };
        short_name = slean_init::core_data::init::prelude::name_mk_simple(s.clone());
        curr_namespace = slean_init::core_data::init::meta::defs::name_replace_prefix(
            p.clone(),
            &root,
            &Name::anonymous(),
        );
    }
    check_if_shadowing_structure_field_term(m, &decl_name)?;
    let decl_name = apply_visibility_term(m, modifiers, decl_name)?;
    if modifiers.is_protected() {
        match curr_namespace.view() {
            NameView::Str { str: s, .. } => {
                let short = slean_init::core_data::init::prelude::name_append(
                    slean_init::core_data::init::prelude::name_mk_simple(s.clone()),
                    short_name,
                );
                Ok((decl_name, short))
            }
            _ => {
                if crate::data::data::name::is_atomic(&short_name) {
                    return term_throw(m, m!("protected declarations must be in a namespace"));
                }
                Ok((decl_name, short_name))
            }
        }
    } else {
        Ok((decl_name, short_name))
    }
}

/// `mkDeclName` specialized at `expandDeclId` (`TermElabM`; the symbol hand-written Rust called
/// through lean-calls): [`mk_decl_name_term`].
#[lean_obj::lean_export(
    "Lean.Elab.mkDeclName._at_.Lean.Elab.expandDeclId.spec_2",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn mk_decl_name_spec(
    m: &mut lean_types::monad::TermM<'_>,
    curr_namespace: Obj,
    modifiers: &Obj,
    short_name: Obj,
) -> TermR<Obj> {
    let (d, s) = mk_decl_name_term(
        m,
        Name::from_obj(curr_namespace),
        Modifiers::cast_ref(modifiers),
        Name::from_obj(short_name),
    )?;
    Ok(Prod::new(d, s).into_obj())
}

// ----- `elabModifiers` (DeclModifiers.lean) at `CommandElabM` and `TermElabM` -----

/// `logLintIf linterOption stx msg` at `TermElabM`: `logLint` when the linter is on (the core
/// options with the environment's linter sets).
pub fn term_log_lint_if(
    m: &mut lean_types::monad::TermM<'_>,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    stx: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Result<(), lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let core = m.inner().inner();
    let opts = core.ctx().to_cold().options().clone();
    let o = crate::elab::log::linter_options_of(core.env(), opts);
    if crate::elab::linter::entries::get_linter_value(opt, &o) {
        crate::core::rt::log::log_warning_at(
            m,
            stx,
            crate::elab::log::lint_message(opt, stx, msg),
        )?;
    }
    Ok(())
}

/// `elabVisibility vis? isExample` at `TermElabM`: `regular` (0), `private` (1) or `public` (2),
/// linting a written modifier that has no effect.
pub fn term_elab_visibility(
    m: &mut lean_types::monad::TermM<'_>,
    vis_q: lean_types::Option<Syntax>,
    is_example: bool,
) -> Result<u8, lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    let env = m.inner().inner().env();
    crate::elab::log::elab_visibility_with(
        m,
        env,
        vis_q,
        is_example,
        term_log_lint_if,
        |m, v, msg| crate::core::rt::monad_env::throw_error_at(m, v, msg),
    )
}

static META_KIND: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    crate::elab::options::name_of(&["Lean", "Parser", "Command", "meta"])
});
static PARTIAL_KIND: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    crate::elab::options::name_of(&["Lean", "Parser", "Command", "partial"])
});

/// `elabModifiers stx isExample`, given the monad's `elabVisibility` and `elabDeclAttrs`: the
/// modifiers `declModifiers` writes (`docComment? attributes? visibility? protected? (meta |
/// noncomputable)? unsafe? (partial | nonrec)?`), the visibility elaborated before the attributes.
fn elab_modifiers_with<H>(
    m: &mut H,
    stx: lean_types::init::prelude::TSyntax,
    is_example: bool,
    vis: impl FnOnce(
        &mut H,
        lean_types::Option<Syntax>,
        bool,
    ) -> Result<u8, lean_types::lean::exception::Exception>,
    decl_attrs: impl FnOnce(
        &mut H,
        &Syntax,
    ) -> Result<LArray<Attribute>, lean_types::lean::exception::Exception>,
) -> Result<Modifiers, lean_types::lean::exception::Exception> {
    use crate::elab::quot::{arg, get_optional, is_none};
    use lean_types::init::prelude::{TSyntax, TSyntaxApi as _};
    let raw = stx.raw().clone();
    let kind_is = |s: &Syntax, k: &Name| {
        &slean_init::core_data::init::prelude::syntax_get_kind(s.clone()) == k
    };
    let compute_kind = if is_none(&arg(&raw, 4)) {
        ComputeKind::Regular
    } else if kind_is(&arg(&arg(&raw, 4), 0), META_KIND.get()) {
        ComputeKind::Meta
    } else {
        ComputeKind::Noncomputable
    };
    let rec_kind = if is_none(&arg(&raw, 6)) {
        RecKind::Default
    } else if kind_is(&arg(&arg(&raw, 6), 0), PARTIAL_KIND.get()) {
        RecKind::Partial
    } else {
        RecKind::Nonrec
    };
    let doc_string_q = match get_optional(&arg(&raw, 0)) {
        Some(d) => lean_types::Option::some(TSyntax::mk(d)),
        None => lean_types::Option::none(),
    };
    let vis_stx = match get_optional(&arg(&raw, 2)) {
        Some(v) => lean_types::Option::some(v),
        None => lean_types::Option::none(),
    };
    let visibility = Visibility::from_repr(vis(m, vis_stx, is_example)?);
    let is_protected = !is_none(&arg(&raw, 3));
    let attrs = match get_optional(&arg(&raw, 1)) {
        None => LArray::new(),
        Some(attrs) => decl_attrs(m, &attrs)?,
    };
    Ok(Modifiers::mk(
        stx,
        doc_string_q,
        visibility,
        is_protected,
        compute_kind,
        rec_kind,
        !is_none(&arg(&raw, 5)),
        attrs,
    ))
}

/// `elabModifiers stx isExample` at `CommandElabM` (src/Lean/Elab/DeclModifiers.lean).
pub fn elab_modifiers_cmd(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: lean_types::init::prelude::TSyntax,
    is_example: bool,
) -> Result<Modifiers, lean_types::lean::exception::Exception> {
    elab_modifiers_with(
        m,
        stx,
        is_example,
        crate::elab::log::elab_visibility,
        crate::elab::attributes::elab_decl_attrs_cmd,
    )
}

/// `elabModifiers stx isExample` at `TermElabM` (src/Lean/Elab/DeclModifiers.lean).
pub fn elab_modifiers_term(
    m: &mut lean_types::monad::TermM<'_>,
    stx: lean_types::init::prelude::TSyntax,
    is_example: bool,
) -> Result<Modifiers, lean_types::lean::exception::Exception> {
    elab_modifiers_with(
        m,
        stx,
        is_example,
        term_elab_visibility,
        crate::elab::attributes::elab_decl_attrs_term,
    )
}
