//! Port of Lean v4.36.0's `src/Lean/Server/Completion/CompletionCollectors.lean` (Copyright Lean
//! FRO, Apache 2.0) on SAFETY.md's safe API, first part: the name matching and type helpers of
//! the collectors (`normPrivateName?`, `matchDecl?`, `matchAtomic`, `truncate`,
//! `stripPrivatePrefix`, `cmpModPrivate`, `NameSetModPrivate.ofArray`,
//! `getDotCompletionTypeNameSet`, `isDefEqToAppOf`, `isDotCompletionMethod`,
//! `isDotIdCompletionMethod`). The collectors themselves run in the module's private
//! `M := ReaderT Context (StateRefT State (CancellableT MetaM))` and stay compiled.

#![forbid(unsafe_code)]

use lean_calls::lean::data::name as name_calls;
use lean_calls::lean::server::completion::completion_utils as utils_calls;
use lean_containers::TreeSetExt as _;
use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;
use std::cmp::Ordering;

type R<T> = Result<T, lean_types::lean::exception::Exception>;

fn mk_simple(s: &LString) -> Name {
    Name::str(Name::anonymous(), s.clone())
}

/// `normPrivateName? declName`.
pub fn norm_private_name_q(m: &mut MetaM<'_>, decl_name: &Name) -> R<Option<Name>> {
    match lean_calls::lean::private_name::private_to_user_name_q(decl_name.clone()).get() {
        None => Ok(Some(decl_name.clone())),
        Some(user_name) => {
            if lean_calls::lean::modifiers::mk_private_name(&m.env(), user_name.clone())
                == *decl_name
            {
                Ok(Some(user_name.clone()))
            } else {
                Ok(None)
            }
        }
    }
}

/// `matchDecl? ns id danglingDot declName`.
pub fn match_decl_q(
    m: &mut MetaM<'_>,
    ns: &Name,
    id: &Name,
    dangling_dot: bool,
    decl_name: &Name,
) -> R<Option<Name>> {
    let Some(decl_name) = norm_private_name_q(m, decl_name)? else {
        return Ok(None);
    };
    if !name_calls::is_prefix_of(ns, &decl_name) {
        return Ok(None);
    }
    let decl_name = lean_calls::init::meta::defs::replace_prefix(decl_name, ns, &Name::anonymous());
    if dangling_dot {
        if name_calls::is_prefix_of(id, &decl_name) {
            let decl_name =
                lean_calls::init::meta::defs::replace_prefix(decl_name, id, &Name::anonymous());
            if name_calls::is_atomic(&decl_name) && !matches!(decl_name.view(), NameView::Anonymous)
            {
                return Ok(Some(decl_name));
            }
        }
    } else if let (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) =
        (id.view(), decl_name.view())
    {
        if p1 == p2 {
            return Ok(if utils_calls::characters_in(s1, s2) {
                Some(mk_simple(s2))
            } else {
                None
            });
        } else if matches!(p1.view(), NameView::Anonymous) {
            return Ok(if utils_calls::characters_in(s1, s2) {
                Some(decl_name.clone())
            } else {
                None
            });
        }
    }
    Ok(None)
}

/// `matchAtomic id declName danglingDot`.
pub fn match_atomic(id: &Name, decl_name: &Name, dangling_dot: bool) -> bool {
    if dangling_dot {
        return false;
    }
    match (id.view(), decl_name.view()) {
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 })
            if matches!(p1.view(), NameView::Anonymous)
                && matches!(p2.view(), NameView::Anonymous) =>
        {
            utils_calls::characters_in(s1, s2)
        }
        _ => false,
    }
}

/// `truncate.go newLen id`.
fn truncate_go(id: &Name, new_len: usize) -> (Name, usize) {
    match id.view() {
        NameView::Anonymous => (id.clone(), 0),
        NameView::Num { .. } => {
            let _: lean_obj::Nat = lean_calls::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
                LString::new(
                    "PANIC at _private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.truncate.go Lean.Server.Completion.CompletionCollectors:177:26: unreachable code has been reached",
                ),
            );
            (Name::anonymous(), 0)
        }
        NameView::Str { pre: p, str: s } => {
            let (p2, len) = truncate_go(p, new_len);
            if len + 1 >= new_len {
                (p2, len)
            } else {
                let opt_dot = if matches!(p.view(), NameView::Anonymous) {
                    0
                } else {
                    1
                };
                let len2 = len + opt_dot + s.as_str().chars().count();
                if len2 <= new_len {
                    (id.clone(), len2)
                } else {
                    // `String.Pos.Raw.extract s 0 ⟨newLen - optDot - len⟩` (a byte position).
                    let stop = (new_len - opt_dot - len).min(s.as_str().len());
                    let st = s.as_str();
                    let stop = if st.is_char_boundary(stop) {
                        stop
                    } else {
                        st.len()
                    };
                    (Name::str(p.clone(), LString::new(&st[..stop])), new_len)
                }
            }
        }
    }
}

/// `truncate id newLen`.
pub fn truncate(id: &Name, new_len: usize) -> Name {
    truncate_go(id, new_len).0
}

/// `stripPrivatePrefix n`.
pub fn strip_private_prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Num { i, .. } if i.to_small() == Some(0) => {
            if lean_calls::lean::private_name::is_private_prefix(n) {
                Name::anonymous()
            } else {
                n.clone()
            }
        }
        _ => n.clone(),
    }
}

/// `cmpModPrivate n₁ n₂`.
pub fn cmp_mod_private(n1: &Name, n2: &Name) -> Ordering {
    let n1 = strip_private_prefix(n1);
    let n2 = strip_private_prefix(n2);
    match (n1.view(), n2.view()) {
        (NameView::Anonymous, NameView::Anonymous) => Ordering::Equal,
        (NameView::Anonymous, _) => Ordering::Less,
        (_, NameView::Anonymous) => Ordering::Greater,
        (NameView::Num { pre: p1, i: i1 }, NameView::Num { pre: p2, i: i2 }) => match i1.cmp(i2) {
            Ordering::Equal => cmp_mod_private(p1, p2),
            o => o,
        },
        (NameView::Num { .. }, NameView::Str { .. }) => Ordering::Less,
        (NameView::Str { .. }, NameView::Num { .. }) => Ordering::Greater,
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) => {
            // `compare` on strings: `String.lt`, the lexicographic order of characters.
            match s1.as_str().chars().cmp(s2.as_str().chars()) {
                Ordering::Equal => cmp_mod_private(p1, p2),
                o => o,
            }
        }
        _ => unreachable!(),
    }
}

/// `NameSetModPrivate.ofArray names`.
pub fn name_set_mod_private_of_array(names: &LArray<Name>) -> TreeSet<Name> {
    names.iter().fold(TreeSet::<Name>::empty(), |s, n| {
        if s.contains(cmp_mod_private, n) {
            s
        } else {
            s.insert(cmp_mod_private, n.clone())
        }
    })
}

/// `getDotCompletionTypeNameSet type`.
pub fn get_dot_completion_type_name_set(m: &mut MetaM<'_>, ty: Expr) -> R<TreeSet<Name>> {
    let names = utils_calls::get_dot_completion_type_names(m, ty)?;
    Ok(name_set_mod_private_of_array(&names))
}

/// `isDefEqToAppOf e declName`.
pub fn is_def_eq_to_app_of(m: &mut MetaM<'_>, e: Expr, decl_name: &Name) -> R<bool> {
    let mut e = e;
    loop {
        let is_const_of = match lean_calls::lean::expr::get_app_fn(&e).view() {
            ExprView::Const {
                decl_name: name, ..
            } => {
                let user = lean_calls::lean::private_name::private_to_user_name_q(name.clone())
                    .get()
                    .cloned();
                user.unwrap_or_else(|| name.clone()) == *decl_name
            }
            _ => false,
        };
        if is_const_of {
            return Ok(true);
        }
        match utils_calls::unfold_definition_guarded_q(m, e)?.get() {
            Some(e2) => e = e2.clone(),
            None => return Ok(false),
        }
    }
}

/// `isDotCompletionMethod typeName info`.
pub fn is_dot_completion_method(
    m: &mut MetaM<'_>,
    type_name: &Name,
    info: &ConstantInfo,
) -> R<bool> {
    let ty = lean_calls::lean::declaration::r_type(info);
    m.forall_telescope_reducing(ty, false, true, |m, xs, _| {
        for x in xs {
            let fvar_id = lean_calls::lean::expr::fvar_id_bang(x);
            let decl = lean_calls::lean::meta::basic::f_var_id_get_decl(m, fvar_id)?;
            let ty = lean_calls::lean::expr::consume_m_data(
                &lean_calls::lean::local_context::r_type(&decl),
            );
            if is_def_eq_to_app_of(m, ty, type_name)? {
                return Ok(true);
            }
        }
        Ok(false)
    })
}

/// `isDotIdCompletionMethod.visit typeNameSet type`.
fn is_dot_id_completion_method_visit(
    m: &mut MetaM<'_>,
    type_name_set: &TreeSet<Name>,
    ty: Expr,
) -> R<bool> {
    let t0 = ty.clone();
    let ty = lean_obj::except::try_catch(
        m,
        |m| lean_calls::lean::meta::whnf::whnf_core_unfolding_annotations(m, ty),
        |_, _| Ok(t0),
    )?;
    if matches!(ty.view(), ExprView::ForallE { .. }) {
        return m.forall_telescope(ty, false, |m, _, ty| {
            is_dot_id_completion_method_visit(m, type_name_set, ty)
        });
    }
    let ty = m.instantiate_mvars(ty);
    let head = lean_calls::lean::expr::get_app_fn(&ty);
    let ExprView::Const {
        decl_name: type_name,
        ..
    } = head.view()
    else {
        return Ok(false);
    };
    if type_name_set.contains(cmp_mod_private, type_name) {
        return Ok(true);
    }
    match utils_calls::unfold_definition_guarded_q(m, ty)?.get() {
        Some(t) => is_dot_id_completion_method_visit(m, type_name_set, t.clone()),
        None => Ok(false),
    }
}

/// `isDotIdCompletionMethod typeNameSet info`.
pub fn is_dot_id_completion_method(
    m: &mut MetaM<'_>,
    type_name_set: &TreeSet<Name>,
    info: &ConstantInfo,
) -> R<bool> {
    let ty = lean_calls::lean::declaration::r_type(info);
    is_dot_id_completion_method_visit(m, type_name_set, ty)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn norm_private_name_q(m: &mut MetaM<'_>, decl_name: Name) -> R<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(super::norm_private_name_q(
            m, &decl_name,
        )?))
    }
    pub fn match_decl_q(
        m: &mut MetaM<'_>,
        ns: &Name,
        id: &Name,
        dangling_dot: bool,
        decl_name: Name,
    ) -> R<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(super::match_decl_q(
            m,
            ns,
            id,
            dangling_dot,
            &decl_name,
        )?))
    }
    pub fn match_atomic(id: &Name, decl_name: &Name, dangling_dot: bool) -> bool {
        super::match_atomic(id, decl_name, dangling_dot)
    }
    pub fn truncate(id: Name, new_len: lean_obj::Nat) -> Name {
        super::truncate(&id, new_len.to_u64().unwrap_or(u64::MAX) as usize)
    }
    pub fn strip_private_prefix(n: &Name) -> Name {
        super::strip_private_prefix(n)
    }
    pub fn cmp_mod_private(n1: Name, n2: Name) -> u8 {
        match super::cmp_mod_private(&n1, &n2) {
            Ordering::Less => 0,
            Ordering::Equal => 1,
            Ordering::Greater => 2,
        }
    }
    pub fn name_set_mod_private_of_array(names: &LArray<Name>) -> TreeSet<Name> {
        super::name_set_mod_private_of_array(names)
    }
    pub fn get_dot_completion_type_name_set(m: &mut MetaM<'_>, ty: Expr) -> R<TreeSet<Name>> {
        super::get_dot_completion_type_name_set(m, ty)
    }
    pub fn is_def_eq_to_app_of(m: &mut MetaM<'_>, e: Expr, decl_name: &Name) -> R<bool> {
        super::is_def_eq_to_app_of(m, e, decl_name)
    }
    pub fn is_dot_completion_method(
        m: &mut MetaM<'_>,
        type_name: Name,
        info: &ConstantInfo,
    ) -> R<bool> {
        super::is_dot_completion_method(m, &type_name, info)
    }
    pub fn is_dot_id_completion_method_visit(
        m: &mut MetaM<'_>,
        type_name_set: TreeSet<Name>,
        ty: Expr,
    ) -> R<bool> {
        super::is_dot_id_completion_method_visit(m, &type_name_set, ty)
    }
    pub fn is_dot_id_completion_method(
        m: &mut MetaM<'_>,
        type_name_set: TreeSet<Name>,
        info: &ConstantInfo,
    ) -> R<bool> {
        super::is_dot_id_completion_method(m, &type_name_set, info)
    }
}
