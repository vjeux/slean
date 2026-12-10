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
