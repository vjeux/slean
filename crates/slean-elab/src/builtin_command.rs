//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinCommand.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): scope management (`addScope`, `addScopes`, `addNamespace`, `popScopes`,
//! `withNamespace`), the scope-name helpers, and the `namespace`/`universe` elaborators. The other
//! command elaborators stay compiled for now.

use crate::command::{get_scope, run};
use crate::options::name_of;
use lean_calls::init::prelude::get_arg;
use lean_obj::{LString, LeanLazy, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, TSyntax};
use lean_types::lean::elab::command::StateApi;
use lean_types::lean::elab::command::scope::{Scope, ScopeApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

type CommandResult<T> = Result<T, Exception>;

fn arg(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

static NAMESPACE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "namespace"]));

fn throw<T>(m: &mut CommandM<'_>, s: &str) -> CommandResult<T> {
    let msg = lean_calls::lean::message::string_to_message_data(LString::new(s));
    lean_calls::lean::elab::command::command_throw_error(m, msg)
        .map(|_| unreachable!("throwError returns no value"))
}

/// `addScope isNewNamespace header newNamespace isNoncomputable isPublic isMeta attrs`: a new scope
/// inheriting the innermost one's flags and attributes, with the namespace registered (and its
/// scoped entries activated when it is new).
#[allow(clippy::too_many_arguments)]
pub fn add_scope(
    m: &mut CommandM<'_>,
    is_new_namespace: bool,
    header: LString,
    new_namespace: Name,
    is_noncomputable: bool,
    is_public: bool,
    is_meta: bool,
    attrs: List<TSyntax>,
) -> CommandResult<()> {
    let ns = new_namespace.clone();
    m.state().update(move |s| {
        let env = lean_calls::lean::namespace::register_namespace(s.env().clone(), ns.clone());
        let head = s
            .scopes()
            .iter()
            .next()
            .cloned()
            .expect("the scope stack is never empty");
        let mut all_attrs: Vec<TSyntax> = head.attrs().iter().cloned().collect();
        all_attrs.extend(attrs.iter().cloned());
        let scope = head
            .clone()
            .with_header(header)
            .with_curr_namespace(ns)
            .with_is_noncomputable(head.is_noncomputable() || is_noncomputable)
            .with_is_public(head.is_public() || is_public)
            .with_is_meta(head.is_meta() || is_meta)
            .with_attrs(List::from_vec(all_attrs));
        let scopes = List::cons(scope, s.scopes().clone());
        s.with_env(env).with_scopes(scopes)
    });
    lean_calls::lean::elab::builtin_command::push_scope_at_add_scope(m)?;
    if is_new_namespace {
        lean_calls::lean::elab::builtin_command::activate_scoped_at_add_scope(m, new_namespace)?;
    }
    Ok(())
}

/// `addScopes.go`: one scope per component of `header`, outermost first.
#[allow(clippy::too_many_arguments)]
pub fn add_scopes_go(
    m: &mut CommandM<'_>,
    is_new_namespace: bool,
    is_noncomputable: bool,
    is_public: bool,
    is_meta: bool,
    attrs: List<TSyntax>,
    header: Name,
) -> CommandResult<()> {
    match header.view() {
        NameView::Anonymous => Ok(()),
        NameView::Str { pre, str } => {
            let (pre, h) = (pre.clone(), str.clone());
            add_scopes_go(
                m,
                is_new_namespace,
                is_noncomputable,
                is_public,
                is_meta,
                attrs.clone(),
                pre,
            )?;
            let curr_namespace = get_scope(m)?.curr_namespace().clone();
            let ns = if is_new_namespace {
                Name::str(curr_namespace, h.clone())
            } else {
                curr_namespace
            };
            add_scope(
                m,
                is_new_namespace,
                h,
                ns,
                is_noncomputable,
                is_public,
                is_meta,
                attrs,
            )
        }
        NameView::Num { .. } => throw(m, "invalid scope"),
    }
}

/// `addScopes header isNewNamespace isNoncomputable isPublic isMeta attrs`.
pub fn add_scopes(
    m: &mut CommandM<'_>,
    header: Name,
    is_new_namespace: bool,
    is_noncomputable: bool,
    is_public: bool,
    is_meta: bool,
    attrs: List<TSyntax>,
) -> CommandResult<()> {
    add_scopes_go(
        m,
        is_new_namespace,
        is_noncomputable,
        is_public,
        is_meta,
        attrs,
        header,
    )
}

/// `addNamespace header`: the scopes of `namespace header`.
pub fn add_namespace(m: &mut CommandM<'_>, header: Name) -> CommandResult<()> {
    add_scopes(m, header, true, false, false, false, List::nil())
}

/// `popScopes numScopes`: `popScope`, `numScopes` times.
pub fn pop_scopes(m: &mut CommandM<'_>, num_scopes: &Nat) -> CommandResult<()> {
    // A count past `u64` never finishes in Lean either.
    let n = num_scopes.to_u64().unwrap_or(u64::MAX);
    for _ in 0..n {
        lean_calls::lean::elab::builtin_command::pop_scope_at_pop_scopes(m)?;
    }
    Ok(())
}

/// `withNamespace ns elabFn`: `elabFn` inside `namespace ns`.
pub fn with_namespace(m: &mut CommandM<'_>, ns: Name, elab_fn: Obj) -> CommandResult<Obj> {
    add_namespace(m, ns.clone())?;
    let a = run(m, &elab_fn)?;
    let n = lean_calls::lean::data::name::get_num_parts(&ns);
    let k = n
        .to_u64()
        .and_then(|k| usize::try_from(k).ok())
        .unwrap_or(usize::MAX);
    m.state().update(move |s| {
        let rest: Vec<Scope> = s.scopes().iter().skip(k).cloned().collect();
        s.with_scopes(List::from_vec(rest))
    });
    pop_scopes(m, &n)?;
    Ok(a)
}

/// `innermostScopeName? scopes`: the innermost scope's name (none for an anonymous section).
pub fn innermost_scope_name_q(scopes: List<Scope>) -> LOption<Name> {
    match scopes.iter().next() {
        Some(s) if s.header().as_str().is_empty() => LOption::none(),
        Some(s) => LOption::some(Name::str(Name::anonymous(), s.header().clone())),
        None => LOption::some(Name::anonymous()),
    }
}

/// `checkEndHeader name scopes`: none when `end name` closes the innermost scopes, otherwise the
/// name it should have used.
pub fn check_end_header(name: Name, scopes: List<Scope>) -> LOption<Name> {
    let ss: Vec<Scope> = scopes.iter().cloned().collect();
    check_end_header_aux(&name, &ss)
}

fn check_end_header_aux(name: &Name, scopes: &[Scope]) -> LOption<Name> {
    match (name.view(), scopes.split_first()) {
        (NameView::Anonymous, _) => LOption::none(),
        (NameView::Str { pre, str: s }, Some((scope, rest))) => {
            let h = scope.header();
            if h.as_str() == s.as_str() {
                match check_end_header_aux(pre, rest).get() {
                    Some(n) => LOption::some(Name::str(n.clone(), s.clone())),
                    None => LOption::none(),
                }
            } else {
                LOption::some(Name::str(Name::anonymous(), h.clone()))
            }
        }
        _ => LOption::some(Name::anonymous()),
    }
}

/// `nameOfScopes ss n`: the names of the innermost `n` scopes, up to an anonymous one.
pub fn name_of_scopes(ss: List<Scope>, n: &Nat) -> Name {
    let v: Vec<Scope> = ss.iter().cloned().collect();
    let k = n
        .to_u64()
        .and_then(|k| usize::try_from(k).ok())
        .unwrap_or(usize::MAX);
    name_of_scopes_aux(&v, k)
}

fn name_of_scopes_aux(ss: &[Scope], n: usize) -> Name {
    if n == 0 {
        return Name::anonymous();
    }
    match ss.split_first() {
        None => Name::anonymous(),
        Some((s, rest)) => {
            if s.header().as_str().is_empty() {
                Name::anonymous()
            } else {
                Name::str(name_of_scopes_aux(rest, n - 1), s.header().clone())
            }
        }
    }
}

/// `findSuffixWithPrefix base seg`: the first suffix of `base` that begins with `seg`.
pub fn find_suffix_with_prefix(base: Name, seg: Name) -> LOption<Name> {
    find_suffix_match(&base, &seg, true).map_or_else(LOption::none, LOption::some)
}

/// `findSuffixWithPrefix.findSuffixMatch base seg allowOffset`.
pub fn find_suffix_with_prefix_find_suffix_match(
    base: Name,
    seg: Name,
    allow_offset: bool,
) -> LOption<Name> {
    find_suffix_match(&base, &seg, allow_offset).map_or_else(LOption::none, LOption::some)
}

fn find_suffix_match(base: &Name, seg: &Name, allow_offset: bool) -> Option<Name> {
    match (base.view(), seg.view()) {
        (_, NameView::Anonymous) => Some(Name::anonymous()),
        (NameView::Anonymous, _) => None,
        (NameView::Num { pre: p, i: n }, NameView::Num { pre: p2, i: n2 }) => {
            if n == n2 {
                if let Some(nm) = find_suffix_match(p, p2, false) {
                    return Some(Name::num(nm, n.clone()));
                }
            }
            if allow_offset {
                Some(Name::num(
                    find_suffix_match(p, seg, allow_offset)?,
                    n.clone(),
                ))
            } else {
                None
            }
        }
        (NameView::Str { pre: p, str: s }, NameView::Str { pre: p2, str: s2 }) => {
            if s.as_str() == s2.as_str() {
                if let Some(nm) = find_suffix_match(p, p2, false) {
                    return Some(Name::str(nm, s.clone()));
                }
            }
            if allow_offset {
                Some(Name::str(
                    find_suffix_match(p, seg, allow_offset)?,
                    s.clone(),
                ))
            } else {
                None
            }
        }
        (NameView::Str { pre: p, str: s }, _) => {
            if allow_offset {
                Some(Name::str(
                    find_suffix_match(p, seg, allow_offset)?,
                    s.clone(),
                ))
            } else {
                None
            }
        }
        (NameView::Num { pre: p, i: n }, _) => {
            if allow_offset {
                Some(Name::num(
                    find_suffix_match(p, seg, allow_offset)?,
                    n.clone(),
                ))
            } else {
                None
            }
        }
    }
}

/// `elabNamespace`: `namespace n`.
pub fn elab_namespace(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), NAMESPACE.get()) {
        return Err(crate::exception::unsupported_syntax_exception());
    }
    let n = arg(&stx, 1);
    add_namespace(m, lean_calls::init::prelude::get_id(&n))
}

/// `elabUniverse`: `universe u v ...`.
pub fn elab_universe(m: &mut CommandM<'_>, n: &Syntax) -> CommandResult<()> {
    for id in lean_calls::init::prelude::get_args(&arg(n, 1)).iter() {
        lean_calls::lean::elab::command::add_univ_level(m, id)?;
    }
    Ok(())
}
