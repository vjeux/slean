//! Port of `Lean.Server.Completion.CompletionUtils`
//! (`src/Lean/Server/Completion/CompletionUtils.lean`): fuzzy character matching, identifier
//! minimization and the type names dot completion resolves against. The two `visit` helpers
//! (in `StateRefT (Array Name) MetaM`) are ported inside their callers and stay compiled as
//! symbols.

use crate::meta::basic::MetaOps;
use lean_obj::except::try_catch;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, NameView, PosRaw};
use lean_types::lean::data::open_decl::{OpenDecl, OpenDeclView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

// ---------------------------------------------------------------------------------------------
// `Lean.String.charactersIn`.

/// `UInt8.toAsciiLower`.
fn ascii_lower(b: u8) -> u8 {
    if b.is_ascii_uppercase() { b + 32 } else { b }
}

/// `UInt8.toAsciiUpper`.
fn ascii_upper(b: u8) -> u8 {
    if b.is_ascii_lowercase() { b - 32 } else { b }
}

/// `Char.toLower` (ASCII letters only).
fn char_lower(c: char) -> char {
    if c.is_ascii_uppercase() {
        char::from(c as u8 + 32)
    } else {
        c
    }
}

/// `Lean.String.charactersIn a b`: whether the characters of `a` occur in `b` in order,
/// compared case-insensitively (`Char.toLower`).
#[lean_obj::lean_export("Lean.String.charactersIn", boxed)]
pub fn string_characters_in(a: &LString, b: &LString) -> bool {
    go_fast_scalar_(a.as_bytes(), b.as_bytes(), 0, 0)
}

fn go_fast_scalar_(a: &[u8], b: &[u8], a_pos: usize, b_pos: usize) -> bool {
    if a_pos < a.len() {
        let a_byte = a[a_pos];
        // A non-ASCII byte of `a` gives up on the fast path.
        if a_byte & 0x80 != 0 {
            go_(a, b, a_pos, b_pos)
        } else {
            scan_(a, b, ascii_lower(a_byte), ascii_upper(a_byte), a_pos, b_pos)
        }
    } else {
        true
    }
}

fn scan_(a: &[u8], b: &[u8], lower: u8, upper: u8, a_pos: usize, mut b_pos: usize) -> bool {
    while b_pos < b.len() {
        let b_byte = b[b_pos];
        if b_byte == lower || b_byte == upper {
            return go_fast_scalar_(a, b, a_pos + 1, b_pos + 1);
        } else if b_byte & 0x80 != 0 {
            // A non-ASCII byte of `b` gives up on the fast path.
            return go_(a, b, a_pos, b_pos);
        }
        b_pos += 1;
    }
    false
}

/// The character at byte `pos` of `s` and the byte position after it (`get'`, `next'`).
fn char_at(s: &[u8], pos: usize) -> (char, usize) {
    let rest = std::str::from_utf8(&s[pos..]).expect("a character boundary of a string");
    let c = rest.chars().next().expect("not at the end");
    (c, pos + c.len_utf8())
}

fn go_(a: &[u8], b: &[u8], mut a_pos: usize, mut b_pos: usize) -> bool {
    loop {
        if a_pos >= a.len() {
            return true;
        }
        if b_pos >= b.len() {
            return false;
        }
        let (ac, a_next) = char_at(a, a_pos);
        let (bc, b_next) = char_at(b, b_pos);
        b_pos = b_next;
        if char_lower(ac) == char_lower(bc) {
            a_pos = a_next;
        }
    }
}

/// `Lean.String.charactersIn.goFastScalar aSize bSize aPos bPos` (the sizes are the strings').
#[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionUtils.0.Lean.String.charactersIn.goFastScalar", erased = [6, 7], boxed, red_arg(x0 borrowed, x1 borrowed, x2, x3, x4, x5), red_arg_boxed)]
pub fn string_characters_in_go_fast_scalar(
    a: &LString,
    b: &LString,
    _a_size: usize,
    _b_size: usize,
    a_pos: usize,
    b_pos: usize,
) -> bool {
    go_fast_scalar_(a.as_bytes(), b.as_bytes(), a_pos, b_pos)
}

/// `Lean.String.charactersIn.scan lower upper aSize bSize aPos bPos`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionUtils.0.Lean.String.charactersIn.scan", erased = [8, 9], boxed, red_arg(x0 borrowed, x1 borrowed, x2, x3, x4, x5, x6, x7), red_arg_boxed)]
pub fn string_characters_in_scan(
    a: &LString,
    b: &LString,
    lower: u8,
    upper: u8,
    _a_size: usize,
    _b_size: usize,
    a_pos: usize,
    b_pos: usize,
) -> bool {
    scan_(a.as_bytes(), b.as_bytes(), lower, upper, a_pos, b_pos)
}

fn byte_idx(p: &PosRaw) -> usize {
    p.byte_idx().to_u64().map_or(usize::MAX, |n| n as usize)
}

/// `Lean.String.charactersIn.go aPos bPos`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Completion.CompletionUtils.0.Lean.String.charactersIn.go",
    boxed
)]
pub fn string_characters_in_go(a: &LString, b: &LString, a_pos: PosRaw, b_pos: PosRaw) -> bool {
    go_(
        a.as_bytes(),
        b.as_bytes(),
        byte_idx(&a_pos),
        byte_idx(&b_pos),
    )
}

// ---------------------------------------------------------------------------------------------
// Identifiers.

fn get_prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
        _ => Name::anonymous(),
    }
}

/// `Lean.Server.Completion.minimizeGlobalIdentifierInContext currNamespace openDecls id`: the
/// shortest name of `id` in the current namespace and under the open declarations.
#[lean_obj::lean_export("Lean.Server.Completion.minimizeGlobalIdentifierInContext", boxed)]
pub fn minimize_global_identifier_in_context(
    curr_namespace: Name,
    open_decls: &List<OpenDecl>,
    id: Name,
) -> Name {
    let mut minimized = minimize_global_identifier_in_context_shorten_in_current_namespace(
        id.clone(),
        curr_namespace,
    );
    for open_decl in open_decls.iter() {
        let candidate = match open_decl.view() {
            OpenDeclView::Simple { ns, except } => {
                let candidate =
                    minimize_global_identifier_in_context_shorten_in_open_namespace(id.clone(), ns);
                if !except.iter().any(|e| *e == candidate) {
                    Some(candidate)
                } else {
                    None
                }
            }
            OpenDeclView::Explicit {
                id: alias,
                decl_name,
            } => {
                if *decl_name == id {
                    Some(alias.clone())
                } else {
                    None
                }
            }
            _ => unreachable!(),
        };
        if let Some(candidate) = candidate
            && crate::data::data::name::get_num_parts(&candidate)
                < crate::data::data::name::get_num_parts(&minimized)
        {
            minimized = candidate;
        }
    }
    minimized
}

/// `minimizeGlobalIdentifierInContext.shortenInCurrentNamespace id currentNamespace`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Completion.CompletionUtils.0.Lean.Server.Completion.minimizeGlobalIdentifierInContext.shortenInCurrentNamespace"
)]
pub fn minimize_global_identifier_in_context_shorten_in_current_namespace(
    id: Name,
    current_namespace: Name,
) -> Name {
    let mut current_namespace = current_namespace;
    loop {
        if matches!(current_namespace.view(), NameView::Anonymous) {
            return id;
        }
        let maybe_shortened = minimize_global_identifier_in_context_shorten_in_open_namespace(
            id.clone(),
            &current_namespace,
        );
        if maybe_shortened != id {
            return maybe_shortened;
        }
        current_namespace = get_prefix(&current_namespace);
    }
}

/// `minimizeGlobalIdentifierInContext.shortenInOpenNamespace id openNamespace`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Completion.CompletionUtils.0.Lean.Server.Completion.minimizeGlobalIdentifierInContext.shortenInOpenNamespace",
    boxed
)]
pub fn minimize_global_identifier_in_context_shorten_in_open_namespace(
    id: Name,
    open_namespace: &Name,
) -> Name {
    if *open_namespace == id {
        id
    } else {
        slean_init::core_data::init::meta::defs::name_replace_prefix(
            id,
            open_namespace,
            &Name::anonymous(),
        )
    }
}

// ---------------------------------------------------------------------------------------------
// Dot completion.

/// `Lean.Server.Completion.unfoldDefinitionGuarded? e`: `unfoldDefinition? e`, `none` on an
/// exception.
#[lean_obj::lean_export("Lean.Server.Completion.unfoldDefinitionGuarded?", boxed)]
pub fn unfold_definition_guarded_q(m: &mut MetaM<'_>, e: Expr) -> Result<LOption<Expr>, Exception> {
    try_catch(
        m,
        |m| crate::meta::whnf::exports::unfold_definition_q(m, e, false),
        |_, _| Ok(LOption::none()),
    )
}

/// `getAllParentStructures typeName` at `MetaM`.
fn get_all_parent_structures(
    m: &mut MetaM<'_>,
    type_name: Name,
) -> Result<LArray<Name>, Exception> {
    Ok(crate::env::structure::direct::get_all_parent_structures(
        m, &type_name,
    ))
}

/// `Lean.Server.Completion.getDotCompletionTypeNames type`: the head constant of `type`, its
/// parent structures, then those of each unfolding.
#[lean_obj::lean_export("Lean.Server.Completion.getDotCompletionTypeNames", boxed)]
pub fn get_dot_completion_type_names(
    m: &mut MetaM<'_>,
    r#type: Expr,
) -> Result<LArray<Name>, Exception> {
    let mut names: Vec<Name> = Vec::new();
    let mut ty = r#type;
    loop {
        let head = crate::data::vocab::expr::get_app_fn(&ty);
        let ExprView::Const {
            decl_name: type_name,
            ..
        } = head.view()
        else {
            break;
        };
        let type_name = type_name.clone();
        names.push(type_name.clone());
        if crate::env::structure::is_structure(m.env(), type_name.clone()) {
            for parent_name in get_all_parent_structures(m, type_name)?.iter() {
                names.push(parent_name.clone());
            }
        }
        match unfold_definition_guarded_q(m, ty)?.get() {
            Some(t) => ty = t.clone(),
            None => break,
        }
    }
    Ok(LArray::from_vec(names))
}

/// `getDotIdCompletionTypeNames.visit type`, the state a Rust vector.
fn dot_id_visit(m: &mut MetaM<'_>, r#type: Expr, names: &mut Vec<Name>) -> Result<(), Exception> {
    try_catch(
        m,
        |m| {
            let ty = try_catch(
                m,
                |m| crate::meta::whnf::exports::whnf_core_unfolding_annotations(m, r#type.clone()),
                |_, _| Ok(r#type.clone()),
            )?;
            if matches!(ty.view(), ExprView::ForallE { .. }) {
                m.forall_telescope(ty, false, |m, _, ty| dot_id_visit(m, ty, names))
            } else {
                let ty = m.instantiate_mvars(ty);
                let head = crate::data::vocab::expr::get_app_fn(&ty);
                let ExprView::Const {
                    decl_name: type_name,
                    ..
                } = head.view()
                else {
                    return Ok(());
                };
                names.push(type_name.clone());
                if let Some(t) = unfold_definition_guarded_q(m, ty.clone())?.get() {
                    dot_id_visit(m, t.clone(), names)?;
                }
                Ok(())
            }
        },
        |_, _| Ok(()),
    )
}

/// `Lean.Server.Completion.getDotIdCompletionTypeNames type`: the type names `.id` notation
/// resolves against (errors ignored).
#[lean_obj::lean_export("Lean.Server.Completion.getDotIdCompletionTypeNames", boxed)]
pub fn get_dot_id_completion_type_names(
    m: &mut MetaM<'_>,
    r#type: Expr,
) -> Result<LArray<Name>, Exception> {
    let mut names = Vec::new();
    dot_id_visit(m, r#type, &mut names)?;
    Ok(LArray::from_vec(names))
}

#[allow(dead_code)]
fn _unused(_: Nat) {}
