//! Port of Lean v4.36.0's `src/Lean/Elab/DeclModifiers.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): declaration modifiers. The `[Monad m] …`-generic elaborators
//! (`checkNotAlreadyDeclared`, `elabVisibility`, `elabModifiers`, `applyVisibility`, `mkDeclName`,
//! `checkIfShadowingStructureField`, `expandOptDocComment?`), `expandDeclId` and the
//! `ToFormat`/`ToString` instances stay compiled.

use lean_calls::init::prelude::{get_arg, get_id, is_ident, mk_null_node};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Prod;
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
pub fn visibility_is_private(v: Visibility) -> bool {
    v == Visibility::Private
}

/// `Visibility.isPublic v`.
pub fn visibility_is_public(v: Visibility) -> bool {
    v == Visibility::Public
}

/// `Visibility.isInferredPublic env v`: whether `v` reads as `public` in `env` (outside a
/// `module`, or while exporting, everything not `private` is).
pub fn visibility_is_inferred_public(env: &LeanEnvironment, v: Visibility) -> bool {
    if env.is_exporting() || !lean_calls::lean::environment::header(env).is_module() {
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
pub fn modifiers_is_private(m: &Modifiers) -> bool {
    visibility_is_private(m.visibility())
}

/// `Modifiers.isPublic m`.
pub fn modifiers_is_public(m: &Modifiers) -> bool {
    visibility_is_public(m.visibility())
}

/// `Modifiers.isInferredPublic env m`.
pub fn modifiers_is_inferred_public(env: &LeanEnvironment, m: &Modifiers) -> bool {
    visibility_is_inferred_public(env, m.visibility())
}

/// `Modifiers.isPartial m`.
pub fn modifiers_is_partial(m: &Modifiers) -> bool {
    m.rec_kind() == RecKind::Partial
}

/// `Modifiers.isNonrec m`.
pub fn modifiers_is_nonrec(m: &Modifiers) -> bool {
    m.rec_kind() == RecKind::Nonrec
}

/// `Modifiers.isMeta m`.
pub fn modifiers_is_meta(m: &Modifiers) -> bool {
    m.compute_kind() == ComputeKind::Meta
}

/// `Modifiers.isNoncomputable m`.
pub fn modifiers_is_noncomputable(m: &Modifiers) -> bool {
    m.compute_kind() == ComputeKind::Noncomputable
}

/// `Modifiers.addAttr modifiers attr`: `attr` last.
pub fn modifiers_add_attr(modifiers: Modifiers, attr: Attribute) -> Modifiers {
    let attrs = modifiers.attrs().clone().push(attr);
    modifiers.with_attrs(attrs)
}

/// `Modifiers.addFirstAttr modifiers attr`: `attr` first.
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
pub fn modifiers_any_attr(modifiers: &Modifiers, p: Obj) -> bool {
    modifiers.attrs().iter().any(|a| holds(&p, a))
}

/// `expandDeclIdCore declId`: a declaration identifier's name and its universe parameter syntax
/// (a bare identifier has none).
pub fn expand_decl_id_core(decl_id: &Syntax) -> Prod<Name, Syntax> {
    if is_ident(decl_id) {
        Prod::new(get_id(decl_id), mk_null_node(LArray::new()))
    } else {
        let id = get_id(&get_arg(decl_id, &Nat::from_u64(0)));
        Prod::new(id, get_arg(decl_id, &Nat::from_u64(1)))
    }
}

/// `expandDeclId currNamespace currLevelNames declId modifiers`: the declaration's short and full
/// names, its universe parameters (the `universe`-declared ones with the `.{u, v}` ones in front,
/// none redeclared) and its doc string.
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
    let level_names = if lean_calls::init::meta::defs::is_none(&opt_univ) {
        curr_level_names
    } else {
        let args = lean_calls::init::prelude::get_args(&lean_calls::init::prelude::get_arg(
            &opt_univ,
            &lean_obj::Nat::from_u64(1),
        ));
        let mut level_names = curr_level_names;
        for id_stx in args.iter().step_by(2) {
            let id = get_id(id_stx);
            if level_names
                .iter()
                .any(|n| lean_calls::init::prelude::name_beq(n, &id))
            {
                let msg = crate::exception::already_declared_universe_level_msg(id);
                return crate::term::term_elab_m::with_ref(m, id_stx, |m| {
                    lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, msg)
                        .map(|_| unreachable!("throwError returns no value"))
                });
            }
            level_names = lean_types::List::cons(id, level_names);
        }
        level_names
    };
    let names = crate::term::term_elab_m::with_ref(m, decl_id, |m| {
        lean_calls::lean::elab::decl_modifiers::mk_decl_name_at_expand_decl_id(
            m,
            curr_namespace,
            modifiers,
            short_name,
        )
    })?;
    Ok(ExpandDeclIdResult::mk(
        names.snd().clone(),
        names.fst().clone(),
        level_names,
        modifiers.doc_string_q().clone(),
    ))
}

/// The `toString` of `instToStringVisibility` (its `_lam_0`).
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
pub fn inst_to_string_modifiers_lam_0(f: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    lean_calls::init::data::format::basic::pretty(
        lean_types::init::data::format::basic::Format::from_obj(f),
        lean_calls::init::data::format::basic::DEF_WIDTH.get(),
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
pub fn inst_to_string_visibility() -> lean_obj::Obj {
    to_string_paps::visibility().into_obj()
}

/// `instToStringModifiers := ⟨toString ∘ format⟩`.
pub fn inst_to_string_modifiers() -> lean_obj::Obj {
    let z = || lean_obj::Obj::boxed(0);
    let fmt = lean_calls::lean::elab::decl_modifiers::INST_TO_FORMAT_MODIFIERS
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
pub fn inst_to_format_modifiers_lam_0(attr: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::attributes::AttributeKind;
    use lean_types::lean::elab::attributes::{Attribute, AttributeApi as _};
    let attr = Attribute::from_obj(attr);
    let kind = match attr.kind() {
        AttributeKind::Global => "",
        AttributeKind::Local => "local ",
        _ => "scoped ",
    };
    let name = lean_calls::init::data::to_string::name::to_string(attr.name().clone(), true);
    let stx = lean_calls::init::data::format::basic::pretty(
        lean_calls::init::data::format::syntax::format_stx(
            attr.stx().clone(),
            lean_types::Option::none(),
            false,
        ),
        lean_calls::init::data::format::basic::DEF_WIDTH.get(),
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
        let s = lean_calls::init::data::format::syntax::format_stx(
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
pub fn inst_to_format_modifiers() -> lean_obj::Obj {
    to_format_paps::modifiers(
        to_format_paps::attr().into_obj(),
        to_format_paps::format().into_obj(),
    )
    .into_obj()
}
