//! Port of Lean v4.37.0's `src/Lean/Elab/BuiltinCommand.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): scope management (`addScope`, `addScopes`, `addNamespace`, `popScopes`,
//! `withNamespace`), the scope-name helpers, and the `namespace`/`universe` elaborators. The other
//! command elaborators stay compiled for now.

use crate::elab::command::{get_scope, run};
use crate::elab::options::name_of;
use lean_obj::{LString, LeanLazy, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, TSyntax};
use lean_types::lean::elab::command::StateApi;
use lean_types::lean::elab::command::scope::{Scope, ScopeApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::{List, ListApi, Option as LOption, OptionApi};
use slean_init::core_data::init::prelude::syntax_get_arg as get_arg;

type CommandResult<T> = Result<T, Exception>;

fn arg(stx: &Syntax, i: u64) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(i))
}

static NAMESPACE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "namespace"]));

fn throw<T>(m: &mut CommandM<'_>, s: &str) -> CommandResult<T> {
    let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    crate::elab::command::throw_error_spec(m, msg)
        .map(|_| unreachable!("throwError returns no value"))
}

/// `addScope isNewNamespace header newNamespace isNoncomputable isPublic isMeta attrs`: a new scope
/// inheriting the innermost one's flags and attributes, with the namespace registered (and its
/// scoped entries activated when it is new).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.addScope",
    boxed
)]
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
        let env = crate::env::namespace::register_namespace(s.env().clone(), ns.clone());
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
    crate::elab::log::push_scope(m);
    if is_new_namespace {
        crate::elab::log::activate_scoped(m, &new_namespace);
    }
    Ok(())
}

/// `addScopes.go`: one scope per component of `header`, outermost first.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.addScopes.go",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.addScopes",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.addNamespace",
    boxed
)]
pub fn add_namespace(m: &mut CommandM<'_>, header: Name) -> CommandResult<()> {
    add_scopes(m, header, true, false, false, false, List::nil())
}

/// `popScopes numScopes`: `popScope`, `numScopes` times.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.popScopes",
    boxed
)]
pub fn pop_scopes(m: &mut CommandM<'_>, num_scopes: &Nat) -> CommandResult<()> {
    // A count past `u64` never finishes in Lean either.
    let n = num_scopes.to_u64().unwrap_or(u64::MAX);
    for _ in 0..n {
        crate::elab::log::pop_scope(m);
    }
    Ok(())
}

/// `withNamespace ns elabFn`: `elabFn` inside `namespace ns`.
#[lean_obj::lean_export("Lean.Elab.Command.withNamespace", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn with_namespace(m: &mut CommandM<'_>, ns: Name, elab_fn: Obj) -> CommandResult<Obj> {
    add_namespace(m, ns.clone())?;
    let a = run(m, &elab_fn)?;
    let n = crate::data::data::name::get_num_parts(&ns);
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.innermostScopeName?"
)]
pub fn innermost_scope_name_q(scopes: List<Scope>) -> LOption<Name> {
    match scopes.iter().next() {
        Some(s) if s.header().as_str().is_empty() => LOption::none(),
        Some(s) => LOption::some(Name::str(Name::anonymous(), s.header().clone())),
        None => LOption::some(Name::anonymous()),
    }
}

/// `checkEndHeader name scopes`: none when `end name` closes the innermost scopes, otherwise the
/// name it should have used.
#[lean_obj::lean_export("_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.checkEndHeader")]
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.nameOfScopes",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.findSuffixWithPrefix"
)]
pub fn find_suffix_with_prefix(base: Name, seg: Name) -> LOption<Name> {
    find_suffix_match(&base, &seg, true).map_or_else(LOption::none, LOption::some)
}

/// `findSuffixWithPrefix.findSuffixMatch base seg allowOffset`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.findSuffixWithPrefix.findSuffixMatch",
    boxed
)]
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
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.namespace",
    decl = "Lean.Elab.Command.elabNamespace",
    lean_src = "Lean/Elab/BuiltinCommand.lean:70",
    range = "70:36-73:45",
    selection = "70:40-70:53"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabNamespace", boxed)]
pub fn elab_namespace(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), NAMESPACE.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let n = arg(&stx, 1);
    add_namespace(m, slean_init::core_data::init::prelude::syntax_get_id(&n))
}

/// `elabUniverse`: `universe u v ...`.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.universe",
    decl = "Lean.Elab.Command.elabUniverse",
    lean_src = "Lean/Elab/BuiltinCommand.lean:122",
    range = "122:35-123:28",
    selection = "122:39-122:51"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabUniverse", boxed)]
pub fn elab_universe(m: &mut CommandM<'_>, n: &Syntax) -> CommandResult<()> {
    for id in slean_init::core_data::init::prelude::syntax_get_args(&arg(n, 1)).iter() {
        crate::elab::command::add_univ_level(m, id)?;
    }
    Ok(())
}

static COMMAND_END: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "end"]));

/// `elabEnd`: `end [Header[.]]`: the innermost scopes (as many as the header has components)
/// closed after the header is checked against their names.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.end",
    decl = "Lean.Elab.Command.elabEnd",
    lean_src = "Lean/Elab/BuiltinCommand.lean:87",
    range = "87:30-108:99",
    selection = "87:34-87:41"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabEnd", boxed)]
pub fn elab_end(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi};
    let n = |i: u64| Nat::from_u64(i);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), COMMAND_END.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let a1 = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(1));
    let (header_q, dangling_dot, end_size) =
        if slean_init::core_data::init::meta::defs::syntax_is_none(&a1) {
            (None, false, n(1))
        } else {
            if !slean_init::core_data::init::prelude::syntax_matches_null(a1.clone(), &n(2)) {
                return Err(crate::elab::exception::unsupported_syntax_exception());
            }
            let ident = slean_init::core_data::init::prelude::syntax_get_arg(&a1, &n(0));
            let t = slean_init::core_data::init::prelude::syntax_get_arg(&a1, &n(1));
            let has_dot = if slean_init::core_data::init::meta::defs::syntax_is_none(&t) {
                false
            } else {
                if !slean_init::core_data::init::prelude::syntax_matches_null(t, &n(2)) {
                    return Err(crate::elab::exception::unsupported_syntax_exception());
                }
                true
            };
            let header = slean_init::core_data::init::prelude::syntax_get_id(&ident);
            let size = crate::data::data::name::get_num_parts(&header);
            (Some(header), has_dot, size)
        };
    let scopes = crate::elab::command::get_scopes(m)?;
    let num_scopes = scopes.iter().count();
    if num_scopes == 1 {
        crate::elab::builtin_command::throw_no_scope(m)?;
    }
    let headers = || {
        List::from_vec(
            scopes
                .iter()
                .map(|s| s.header().clone())
                .collect::<Vec<LString>>(),
        )
    };
    match header_q {
        None => {
            let info = CompletionInfo::end_section(stx.clone(), LOption::none(), false, headers());
            crate::elab::info_tree::main::add_completion_info(m, info);
            if let Some(name) = innermost_scope_name_q(scopes.clone()).get().cloned() {
                throw_missing_name(m, name)?;
                return Ok(());
            }
        }
        Some(header) => {
            if end_size >= Nat::from_u64(num_scopes as u64) {
                throw_too_many_scope_components(m, header, scopes.clone())?;
                return Ok(());
            }
            let info = CompletionInfo::end_section(
                stx.clone(),
                LOption::some(header.clone()),
                dangling_dot,
                headers(),
            );
            crate::elab::info_tree::main::add_completion_info(m, info);
            let scopes_name = name_of_scopes(scopes.clone(), &end_size);
            if !lean_types::externs::init::prelude::name_beq(&scopes_name, &header) {
                if lean_types::externs::init::prelude::name_beq(&scopes_name, &Name::anonymous()) {
                    throw_unnecessary_scope_name(m, header)?;
                } else {
                    throw_scope_name_mismatch(m, header, scopes.clone(), &end_size)?;
                }
                return Ok(());
            }
        }
    }
    let k = end_size.to_u64().unwrap_or(u64::MAX) as usize;
    let s = m.with_state(|s| s.clone());
    let rest: Vec<Scope> = s.scopes().iter().skip(k).cloned().collect();
    m.state().set(s.with_scopes(List::from_vec(rest)));
    pop_scopes(m, &end_size)
}

// ---------------------------------------------------------------------------------------------
// `open`, `set_option`, `unlock_limits` and the small commands.

static COMMAND_OPEN: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "open"]));

/// `modifyScope f` for a Rust `f`.
fn modify_scope_r(m: &mut CommandM<'_>, f: impl FnOnce(Scope) -> Scope) {
    m.state().update(|s| {
        let scopes: Vec<Scope> = s.scopes().iter().cloned().collect();
        let mut it = scopes.into_iter();
        let head = it
            .next()
            .expect("modifyScope: the scope stack is never empty");
        let mut out = vec![f(head)];
        out.extend(it);
        s.with_scopes(List::from_vec(out))
    });
}

/// `withRef ref x` in `CommandElabM`.
pub(crate) fn with_ref_cmd<R>(
    m: &mut CommandM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut CommandM<'_>) -> R,
) -> R {
    use lean_types::lean::elab::command::ContextApi as _;
    let ctx = m.ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, ctx.r#ref());
    let ctx = ctx.with_ref(new_ref);
    m.with_ctx(&ctx, f)
}

/// `elabOpen`: `open decls`: the current scope's open declarations replaced by the elaborated
/// ones.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.open",
    decl = "Lean.Elab.Command.elabOpen",
    lean_src = "Lean/Elab/BuiltinCommand.lean:144",
    range = "144:31-148:31",
    selection = "144:35-144:43"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabOpen", boxed)]
pub fn elab_open(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), COMMAND_OPEN.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let decl = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(1));
    let open_decls = crate::elab::open::elab_open_decl(m, &decl, &mut |m, id_stx, decl_name| {
        // `liftTermElabM <| checkDeprecatedOpenedName idStx declName`
        let check = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
            vec![id_stx.clone().into_obj(), decl_name.clone().into_obj()],
            0,
            |t, caps, _| {
                crate::elab::open::check_deprecated_opened_name(
                    t.inner_mut(),
                    <Syntax as lean_obj::Value>::cast_ref(&caps[0]),
                    <Name as lean_obj::Value>::cast_ref(&caps[1]),
                )
                .map(|()| Obj::boxed(0))
                .map_err(|e| e.into_obj())
            },
        );
        crate::elab::command::lift_term_elab_m(m, check.into_obj()).map(drop)
    })?;
    modify_scope_r(m, move |scope| scope.with_open_decls(open_decls));
    Ok(())
}

/// `elabSetOption`: `set_option name value`: the scope's options (and the recursion depth
/// limit) updated, after the deprecation check.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.set_option",
    decl = "Lean.Elab.Command.elabSetOption",
    lean_src = "Lean/Elab/BuiltinCommand.lean:464",
    range = "464:37-467:57",
    selection = "464:41-464:54"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabSetOption", boxed)]
pub fn elab_set_option(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let (a1, a3) = (
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(1)),
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(3)),
    );
    let (options, decl) = crate::elab::set_option::elab_set_option(m, &a1, &a3)?;
    let id = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &slean_init::core_data::init::prelude::syntax_get_id(&a1),
    );
    with_ref_cmd(m, &a1, move |m| {
        crate::elab::set_option::check_deprecated_option(m, &id, &decl)
    })?;
    // `maxRecDepth.get options`.
    let depth = {
        use lean_types::lean::data::options::OptionApi as _;
        let o = crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get();
        lean_obj::Value::from_obj(crate::data::data::options::options_get(
            lean_obj::retype(
                crate::lean_globals::lean::data::kv_map::INST_VALUE_NAT
                    .get()
                    .clone(),
            ),
            &options,
            o.name(),
            lean_obj::Value::as_obj(o.def_value()),
        ))
    };
    m.state().update(|s| s.with_max_rec_depth(depth));
    modify_scope_r(m, move |scope| scope.with_opts(options));
    Ok(())
}

/// `elabUnlockLimits`: `unlock_limits`: the heartbeat, recursion depth and instance heartbeat
/// limits off.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.unlock_limits",
    decl = "Lean.Elab.Command.elabUnlockLimits",
    lean_src = "Lean/Elab/BuiltinCommand.lean:524"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabUnlockLimits", boxed, red_arg(x2 borrowed, void), red_arg_boxed)]
pub fn elab_unlock_limits(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    let opts = crate::elab::command::get_scope(m)?.opts().clone();
    let zero = || Nat::from_u64(0);
    // `opt.set o 0`.
    let set = |o, opt: &lean_types::lean::data::options::Option<Nat>| {
        use lean_types::lean::data::options::OptionApi as _;
        crate::data::data::options::options_set(
            ::lean_obj::retype(
                crate::lean_globals::lean::data::kv_map::INST_VALUE_NAT
                    .get()
                    .clone(),
            ),
            o,
            opt.name().clone(),
            ::lean_obj::retype(zero()),
        )
    };
    let opts = set(
        opts,
        crate::lean_globals::lean::core_m::MAX_HEARTBEATS.get(),
    );
    let opts = set(
        opts,
        crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get(),
    );
    let opts = set(
        opts,
        crate::lean_globals::lean::meta::synth_instance::MAX_HEARTBEATS.get(),
    );
    modify_scope_r(m, move |scope| scope.with_opts(opts));
    m.state().update(|s| s.with_max_rec_depth(zero()));
    Ok(())
}

/// `hasNoErrorMessages`: no error in the message log.
#[lean_obj::lean_export("Lean.Elab.Command.hasNoErrorMessages", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn has_no_error_messages(m: &mut CommandM<'_>) -> CommandResult<bool> {
    Ok(!m.with_state(|s| crate::data::vocab::message::has_errors(s.messages())))
}

/// `elabEndLocalScope`: the internal `end_local_scope n` (of `cmd in cmd`).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.InternalSyntax.end_local_scope",
    decl = "Lean.Elab.Command.elabEndLocalScope",
    lean_src = "Lean/Elab/BuiltinCommand.lean:120"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabEndLocalScope", boxed)]
pub fn elab_end_local_scope(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let depth = slean_init::core_data::init::meta::defs::syntax_to_nat(
        &slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(1)),
    );
    crate::elab::log::set_delimits_local(m, &depth);
    Ok(())
}

/// `elabWithoutCheckDeprecated`: the internal `without_check_deprecated cmd` (which `expandInCmd`
/// puts in front of a deprecated declaration): `cmd` elaborated without reporting deprecated
/// constants and syntax.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.InternalSyntax.without_check_deprecated",
    decl = "Lean.Elab.Command.elabWithoutCheckDeprecated",
    lean_src = "Lean/Elab/BuiltinCommand.lean:537"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabWithoutCheckDeprecated", boxed)]
pub fn elab_without_check_deprecated(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let cmd = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(1));
    crate::elab::command::without_check_deprecated(m, |m| {
        crate::elab::command::elab_command(m, cmd)
    })
}

static DECLARATION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "declaration"]));
static DEPRECATED_ATTR: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "deprecated"]));
static WITHOUT_CHECK_DEPRECATED: LeanLazy<Name> = LeanLazy::new(|| {
    name_of(&[
        "Lean",
        "Parser",
        "Command",
        "InternalSyntax",
        "without_check_deprecated",
    ])
});

/// `isDeprecatedDeclSyntax cmd` (private): whether `cmd` is a declaration with a `@[deprecated]`
/// attribute, possibly preceded by further `in` commands.
pub fn is_deprecated_decl_syntax(cmd: &Syntax) -> bool {
    use slean_init::core_data::init::prelude::{syntax_get_arg, syntax_is_of_kind};
    if syntax_is_of_kind(cmd.clone(), IN_CMD.get()) {
        is_deprecated_decl_syntax(&syntax_get_arg(cmd, &Nat::from_u64(2)))
    } else if syntax_is_of_kind(cmd.clone(), DECLARATION.get()) {
        let mods = syntax_get_arg(cmd, &Nat::from_u64(0));
        let attrs_q = slean_init::core_data::init::prelude::syntax_get_optional_q(&syntax_get_arg(
            &mods,
            &Nat::from_u64(1),
        ));
        attrs_q.get().is_some_and(|attrs| {
            slean_init::core_data::init::meta::defs::syntax_get_sep_args(&syntax_get_arg(
                attrs,
                &Nat::from_u64(1),
            ))
            .iter()
            .any(|a| syntax_is_of_kind(syntax_get_arg(a, &Nat::from_u64(1)), DEPRECATED_ATTR.get()))
        })
    } else {
        false
    }
}

/// The export of `isDeprecatedDeclSyntax`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.isDeprecatedDeclSyntax",
    boxed
)]
pub fn entry_is_deprecated_decl_syntax(cmd: Syntax) -> bool {
    is_deprecated_decl_syntax(&cmd)
}

/// `elabEoi`: end of input.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.eoi",
    decl = "Lean.Elab.Command.elabEoi",
    lean_src = "Lean/Elab/BuiltinCommand.lean:494",
    range = "494:43-495:8",
    selection = "494:47-494:54"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabEoi", boxed, red_arg(void), red_arg_boxed)]
pub fn elab_eoi(_m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    Ok(())
}

/// `elabExit`: `exit`, a warning.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.exit",
    decl = "Lean.Elab.Command.elabExit",
    lean_src = "Lean/Elab/BuiltinCommand.lean:488",
    range = "488:44-489:45",
    selection = "488:48-488:56"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabExit", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn elab_exit(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
        "using 'exit' to interrupt Lean",
    ));
    crate::elab::log::log_warning(m, msg)?;
    Ok(())
}

/// `elabChoiceAux choiceStx i`: the first alternative from `i` on whose elaborator accepts it
/// (recorded as the choice node's resolution).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.elabChoiceAux",
    boxed
)]
pub fn elab_choice_aux(m: &mut CommandM<'_>, choice_stx: Syntax, i: Nat) -> CommandResult<()> {
    if !(i < slean_init::core_data::init::prelude::syntax_get_num_args(&choice_stx)) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let r = (|| -> CommandResult<()> {
        crate::elab::command::elab_command(
            m,
            slean_init::core_data::init::prelude::syntax_get_arg(&choice_stx, &i),
        )?;

        use lean_types::lean::elab::info_tree::types::{
            ChoiceResolutionInfo, ChoiceResolutionInfoApi, Info, InfoApi,
        };
        let info = Info::of_choice_resolution_info(ChoiceResolutionInfo::mk(
            choice_stx.clone(),
            i.clone(),
        ));
        crate::elab::info_tree::main::push_info_leaf(m, info);

        Ok(())
    })();
    match r {
        Ok(()) => Ok(()),
        // `catchInternalId unsupportedSyntaxExceptionId`.
        Err(ex) => {
            if crate::elab::exception::is_unsupported_syntax_exception(&ex) {
                elab_choice_aux(m, choice_stx, i.add(&Nat::from_u64(1)))
            } else {
                Err(ex)
            }
        }
    }
}

/// `elabChoice`: a command choice node: its alternatives tried in order.
#[lean_obj::builtin_command_elab(
    "choice",
    decl = "Lean.Elab.Command.elabChoice",
    lean_src = "Lean/Elab/BuiltinCommand.lean:119",
    range = "119:31-120:29",
    selection = "119:35-119:45"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabChoice", boxed)]
pub fn elab_choice(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    elab_choice_aux(m, stx, Nat::from_u64(0))
}

/// `throwNoScope`: the error for `end` with no open scope.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.throwNoScope",
    boxed
)]
pub fn throw_no_scope(m: &mut CommandM<'_>) -> CommandResult<()> {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let msg = MessageData::compose(
        text("Invalid `end`: There is no current scope to end"),
        crate::data::vocab::message::message_note(text(
            "Scopes are introduced using `namespace` and `section`",
        )),
    );
    crate::elab::log::throw_error::<lean_obj::Obj>(m, msg)?;
    Ok(())
}

/// `containsId ids id`: whether the identifier `id` is among `ids` (a hole never is).
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.containsId",
    boxed
)]
pub fn contains_id(ids: &lean_obj::LArray<TSyntax>, id: &TSyntax) -> bool {
    let raw = |t: &TSyntax| Syntax::from_obj(lean_obj::Value::as_obj(t).clone());
    let id = raw(id);
    slean_init::core_data::init::prelude::syntax_is_ident(&id)
        && ids.iter().any(|i| {
            slean_rt::containers::name::quick_cmp(
                &slean_init::core_data::init::prelude::syntax_get_id(&raw(i)),
                &slean_init::core_data::init::prelude::syntax_get_id(&id),
            ) == std::cmp::Ordering::Equal
        })
}

/// `elabInitQuot`: `init_quot`: the quotient primitives added to the environment.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.init_quot",
    decl = "Lean.Elab.Command.elabInitQuot",
    lean_src = "Lean/Elab/BuiltinCommand.lean:125",
    range = "125:36-128:67",
    selection = "125:40-125:52"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabInitQuot", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn elab_init_quot(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    use lean_types::lean::declaration::{Declaration, DeclarationApi};
    let k = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::CoreFamily>(
        0,
        |m, _args| {
            crate::env::add_decl::add_decl(m, Declaration::quot_decl(), false)
                .map(|_| Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    crate::elab::command::lift_core_m(m, lean_obj::Value::into_obj(k))?;
    Ok(())
}

/// `elabInclude`: `include x y`: the named section variables always included from now on (and no
/// longer omitted).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.include",
    decl = "Lean.Elab.Command.elabInclude",
    lean_src = "Lean/Elab/BuiltinCommand.lean:554"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabInclude", boxed)]
pub fn elab_include(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Command", "include"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let ids =
        slean_init::core_data::init::prelude::syntax_get_args(&get_arg(&stx, &Nat::from_u64(1)));
    let sc = get_scope(m)?;
    let mut vars: Vec<Name> = Vec::new();
    for d in sc.var_decls().iter() {
        let d = Syntax::from_obj(lean_obj::Value::as_obj(d).clone());
        vars.extend(
            crate::elab::command::get_bracketed_binder_ids(m, d)?
                .iter()
                .cloned(),
        );
    }
    let eq = |a: &Name, b: &Name| {
        slean_rt::containers::name::quick_cmp(a, b) == std::cmp::Ordering::Equal
    };
    let mut uids: Vec<Name> = Vec::new();
    for id in ids.iter() {
        let n = slean_init::core_data::init::prelude::syntax_get_id(id);
        match vars.iter().position(|v| eq(v, &n)) {
            Some(idx) => uids.push(
                sc.var_u_ids()
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| <Name as NameApi>::anonymous()),
            ),
            None => {
                let text = |s: &str| {
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
                };
                let msg = [
                    text("invalid 'include', variable `"),
                    crate::data::vocab::message_format::of_syntax(id.clone()),
                    text("` has not been declared in the current scope"),
                ]
                .into_iter()
                .reduce(MessageData::compose)
                .expect("nonempty");
                crate::elab::log::throw_error::<lean_obj::Obj>(m, msg)?;
                return Ok(());
            }
        }
    }
    modify_scope_r(m, |sc| {
        let mut included: Vec<Name> = sc.included_vars().iter().cloned().collect();
        included.extend(uids.iter().cloned());
        let omitted: Vec<Name> = sc
            .omitted_vars()
            .iter()
            .filter(|o| !uids.iter().any(|u| eq(u, o)))
            .cloned()
            .collect();
        sc.with_included_vars(List::from_vec(included))
            .with_omitted_vars(List::from_vec(omitted))
    });
    Ok(())
}

/// `elabWithExporting`: `#with_exporting cmd`: `cmd` elaborated in the exporting context.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.withExporting",
    decl = "Lean.Elab.Command.elabWithExporting",
    lean_src = "Lean/Elab/BuiltinCommand.lean:726"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabWithExporting", boxed)]
pub fn elab_with_exporting(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Command", "withExporting"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let cmd = lean_obj::Shared::new(slean_init::core_data::init::prelude::syntax_get_arg(
        &stx,
        &Nat::from_u64(1),
    ));
    let k = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _args| {
            crate::elab::command::elab_command(m, cmd.get().clone())
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    crate::elab::log::with_exporting(m, lean_obj::Value::into_obj(k), true)?;
    Ok(())
}

/// `elabExport`: `export ns (x y)`: aliases `currNamespace.x` for the resolved `ns.x`.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.export",
    decl = "Lean.Elab.Command.elabExport",
    lean_src = "Lean/Elab/BuiltinCommand.lean:130",
    range = "130:33-142:99",
    selection = "130:37-130:47"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabExport", boxed)]
pub fn elab_export(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use crate::elab::info_tree::main::InfoTreeM;
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Command", "export"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let ns = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(1));
    let ids =
        slean_init::core_data::init::prelude::syntax_get_args(&get_arg(&stx, &Nat::from_u64(3)));
    let nss = crate::elab::log::resolve_namespace(m, &ns)?;
    let curr = get_scope(m)?.curr_namespace().clone();
    let self_export = {
        let v: Vec<&Name> = nss.iter().collect();
        v.len() == 1
            && slean_rt::containers::name::quick_cmp(v[0], &curr) == std::cmp::Ordering::Equal
    };
    if self_export {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "invalid 'export', self export",
        ));
        crate::elab::log::throw_error::<lean_obj::Obj>(m, msg)?;
        return Ok(());
    }
    let mut aliases: Vec<(Name, Name)> = Vec::new();
    for id_stx in ids.iter() {
        let id = slean_init::core_data::init::prelude::syntax_get_id(id_stx);
        let decl_name = crate::elab::open::resolve_name_using_namespaces(m, &nss, id_stx)?;
        if m.get_info_state().enabled() {
            crate::elab::log::add_const_info(m, &id_stx, &decl_name, LOption::none())?;
        }
        aliases.push((
            slean_init::core_data::init::prelude::name_append(curr.clone(), id),
            decl_name,
        ));
    }
    m.state().update(|s| {
        let mut env = s.env().clone();
        for (a, e) in aliases {
            env = crate::env::resolve_name::add_alias(env, a, e);
        }
        s.with_env(env)
    });
    Ok(())
}

/// `elabCheck`: `#check e` (stuck instance problems ignored).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.check",
    decl = "Lean.Elab.Command.elabCheck",
    lean_src = "Lean/Elab/BuiltinCommand.lean:263",
    range = "263:50-263:118",
    selection = "263:54-263:63"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabCheck", boxed)]
pub fn elab_check(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    elab_check_core(m, true, stx)?;
    Ok(())
}

/// `elabSynth`: `#synth C`: the instance found for `C`, logged (the environment left unchanged).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.synth",
    decl = "Lean.Elab.Command.elabSynth",
    lean_src = "Lean/Elab/BuiltinCommand.lean:454",
    range = "454:32-462:11",
    selection = "454:36-454:45"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabSynth", boxed)]
pub fn elab_synth(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let term = lean_obj::Shared::new(slean_init::core_data::init::prelude::syntax_get_arg(
        stx,
        &Nat::from_u64(1),
    ));
    let body = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |m, _args| {
            let term = term.get();
            (|| -> CommandResult<()> {
                let inst = crate::elab::term::term_elab_m::elab_term(
                    m,
                    term.clone(),
                    LOption::none(),
                    true,
                    true,
                )?;
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
                let inst = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, inst)?;
                let val = crate::meta::synth_instance::exports::synth_instance(
                    m.inner_mut(),
                    inst,
                    LOption::none(),
                )?;
                crate::elab::log::log_info(
                    m,
                    crate::data::vocab::message_format::of_expr_port(val),
                )?;
                Ok(())
            })()
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
        },
    );
    let body = lean_obj::Shared::new(lean_obj::Value::into_obj(body));
    let elab_fn = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, _args| {
            crate::elab::term::term_elab_m::with_decl_name(
                m,
                name_of(&["_synth_cmd"]),
                body.get().clone(),
            )
            .map_err(|e| e.into_obj())
        },
    );
    let elab_fn = lean_obj::Shared::new(lean_obj::Value::into_obj(elab_fn));
    let run = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _args| {
            crate::elab::command::run_term_elab_m(m, elab_fn.get().clone())
                .map_err(|e| e.into_obj())
        },
    );
    let env = m.with_state(|s| s.env().clone());
    crate::elab::log::with_env(
        m,
        crate::env::environment::unlock_async(env),
        lean_obj::Value::into_obj(run),
    )?;
    Ok(())
}

/// `elabCheckCore ignoreStuckTC`: `#check e`: a constant's signature, or the type of the elaborated
/// term (the environment left unchanged).
#[lean_obj::lean_export("Lean.Elab.Command.elabCheckCore", boxed)]
pub fn elab_check_core(
    m: &mut CommandM<'_>,
    ignore_stuck_tc: bool,
    stx: Syntax,
) -> CommandResult<()> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name_of(&["Lean", "Parser", "Command", "check"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let tk = lean_obj::Shared::new(slean_init::core_data::init::prelude::syntax_get_arg(
        &stx,
        &Nat::from_u64(0),
    ));
    let term = lean_obj::Shared::new(slean_init::core_data::init::prelude::syntax_get_arg(
        &stx,
        &Nat::from_u64(1),
    ));
    let body = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |m, _args| {
            let (tk, term) = (tk.get(), term.get());
            (|| -> CommandResult<()> {
                use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi};
                use lean_types::lean::message::{MessageData, MessageDataApi};
                if slean_init::core_data::init::prelude::syntax_is_ident(&term) {
                    let r = (|| -> CommandResult<bool> {
                        let cs = crate::elab::info_tree::main::realize_global_const_with_infos(
                            m.inner_mut().inner_mut(),
                            &term,
                            None,
                        )?;
                        if let Some(c) = cs.iter().next().cloned() {
                            let info = CompletionInfo::id(
                                term.clone(),
                                slean_init::core_data::init::prelude::syntax_get_id(&term),
                                false,
                                crate::lean_globals::lean::local_context::EMPTY
                                    .get()
                                    .clone(),
                                LOption::none(),
                            );
                            crate::elab::info_tree::main::add_completion_info(m, info);
                            crate::elab::log::log_info_at(
                                m,
                                &tk,
                                crate::pp::pretty_printer::entries5::signature(c),
                            )?;
                            return Ok(true);
                        }
                        Ok(false)
                    })();
                    match r {
                        Ok(true) => return Ok(()),
                        Ok(false) => {}
                        Err(ex)
                            if crate::env::exception::is_interrupt(&ex)
                                || crate::env::core_m::is_runtime(ex.clone()) =>
                        {
                            return Err(ex);
                        }
                        Err(_) => {}
                    }
                }
                let e = crate::elab::term::term_elab_m::elab_term(
                    m,
                    term.clone(),
                    LOption::none(),
                    true,
                    true,
                )?;
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(
                    m,
                    ignore_stuck_tc,
                )?;
                let tk2 = tk.clone();
                let e2 = e.clone();
                crate::elab::term::term_elab_m::with_ref(m, &tk2, move |m| {
                    crate::meta::check::exports::check(
                        m.inner_mut(),
                        e2,
                        lean_types::init::meta_types::TransparencyMode::from_repr(0),
                    )
                    .map(|_| ())
                })?;
                let e = crate::elab::term::term_elab_m::instantiate_mvars_spec(m, e)?;
                let never = crate::elab::port_util::closure_fn(1, |_args| Obj::boxed(0));
                let e = crate::elab::term::term_elab_m::level_mvar_to_param(
                    m,
                    e,
                    lean_obj::Value::into_obj(never),
                )?;
                if crate::data::util::sorry::is_synthetic_sorry(&e) {
                    return Ok(());
                }
                let ty =
                    crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
                let msg = MessageData::compose(
                    MessageData::compose(
                        crate::data::vocab::message_format::of_expr_port(e),
                        crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new(" : "),
                        ),
                    ),
                    crate::data::vocab::message_format::of_expr_port(ty),
                );
                crate::elab::log::log_info_at(m, &tk, msg)?;
                Ok(())
            })()
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
        },
    );
    let body = lean_obj::Shared::new(lean_obj::Value::into_obj(body));
    let elab_fn = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, _args| {
            crate::elab::term::term_elab_m::with_decl_name(
                m,
                name_of(&["_check"]),
                body.get().clone(),
            )
            .map_err(|e| e.into_obj())
        },
    );
    let elab_fn = lean_obj::Shared::new(lean_obj::Value::into_obj(elab_fn));
    let run = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _args| {
            crate::elab::command::run_term_elab_m(m, elab_fn.get().clone())
                .map_err(|e| e.into_obj())
        },
    );
    let env = m.with_state(|s| s.env().clone());
    crate::elab::log::with_env(
        m,
        crate::env::environment::unlock_async(env),
        lean_obj::Value::into_obj(run),
    )?;
    Ok(())
}

static COMMENT_BODY: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "commentBody"]));
static VERSO_COMMENT_BODY: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "versoCommentBody"]));

/// `runTermElabM fun _ => x` with a Rust body.
fn run_term_elab_m_r(
    m: &mut CommandM<'_>,
    f: impl Fn(&mut lean_types::monad::TermM<'_>) -> CommandResult<Obj> + Send + Sync + 'static,
) -> CommandResult<Obj> {
    use lean_obj::Value as _;
    let k = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, _| f(m).map_err(|e| e.into_obj()),
    );
    crate::elab::command::run_term_elab_m(m, k.into_obj())
}

/// `throwErrorAt ref msg` in `CommandElabM`.
fn throw_error_at<T>(
    m: &mut CommandM<'_>,
    r: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> CommandResult<T> {
    with_ref_cmd(m, r, |m| {
        crate::elab::command::throw_error_spec(m, msg)
            .map(|_| unreachable!("throwError returns no value"))
    })
}

/// `elabModuleDoc stx`: a Markdown module doc added to the main module's docs (unless Verso
/// content is present), a Verso one elaborated (or its parse failure reported).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.moduleDoc",
    decl = "Lean.Elab.Command.elabModuleDoc",
    lean_src = "Lean/Elab/BuiltinCommand.lean:18",
    range = "18:34-24:73",
    selection = "18:38-18:51"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabModuleDoc", boxed)]
pub fn elab_module_doc(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_types::init::prelude::SyntaxView;

    use lean_types::lean::doc_string::extension::{ModuleDoc, ModuleDocApi as _};
    let Some(range) = crate::elab::log::get_declaration_range_q(m, &stx)
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let body = arg(&stx, 1);
    let markdown_doc: Option<LString> = match body.view() {
        SyntaxView::Node { kind, args, .. }
            if *kind == *COMMENT_BODY.get()
                && args.len() == 2
                && matches!(
                    args.iter().next().map(|a| a.view()),
                    Some(SyntaxView::Atom { .. })
                ) =>
        {
            match args.iter().next().map(|a| a.view()) {
                Some(SyntaxView::Atom { val, .. }) => Some(val.clone()),
                _ => unreachable!(),
            }
        }
        _ => None,
    };
    if let Some(doc) = markdown_doc {
        let env = m.with_state(|s| s.env().clone());
        if crate::parser::safe::doc_extension::entries::is_empty(
            &crate::parser::safe::doc_extension::rest::get_main_verso_module_docs(env),
        ) {
            m.state().update(move |s| {
                let env = crate::parser::safe::doc_extension::rest::add_main_module_doc(
                    s.env().clone(),
                    ModuleDoc::mk(doc, range),
                );
                s.with_env(env)
            });
            return Ok(());
        } else {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(
                LString::new(
                    "Can't add Markdown-format module docs because there is already Verso-format content present.",
                ),
            );
            return crate::elab::command::throw_error_spec(m, msg)
                .map(|_| unreachable!("throwError returns no value"));
        }
    }
    match body.view() {
        SyntaxView::Node { kind, .. } if *kind == *VERSO_COMMENT_BODY.get() => {
            use lean_types::lean::doc_string::add::{
                VersoDocstringMarkupView, VersoDocstringViewApi as _,
            };
            let view = crate::doc::doc_string::add::verso_docstring_view_of(&TSyntax::from_obj(
                stx.clone().into_obj(),
            ));
            match view.markup().view() {
                VersoDocstringMarkupView::ParseFailure { .. } => {
                    let view = lean_obj::Shared::new(view.clone());
                    run_term_elab_m_r(m, move |m| {
                        crate::doc::doc_string::add::report_verso_parse_failure(
                            m.inner_mut().inner_mut(),
                            view.get(),
                        )
                        .map(|()| lean_obj::Obj::boxed(0))
                    })?;
                }
                VersoDocstringMarkupView::Document { doc } => {
                    let (doc, range) = (
                        lean_obj::Shared::new(doc.clone()),
                        lean_obj::Shared::new(range.clone()),
                    );
                    run_term_elab_m_r(m, move |m| {
                        crate::doc::doc_string::add::add_verso_mod_doc_string(
                            m,
                            range.get().clone(),
                            doc.get(),
                        )
                        .map(|()| lean_obj::Obj::boxed(0))
                    })?;
                }
                VersoDocstringMarkupView::_Phantom(..) => unreachable!(),
            }
            Ok(())
        }
        _ => {
            use lean_types::lean::message::MessageDataApi as _;
            let msg = lean_types::lean::message::MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "unexpected module doc string",
                )),
                crate::data::vocab::message::indent_d(
                    crate::data::vocab::message_format::of_syntax(stx.clone()),
                ),
            );
            throw_error_at(m, &stx, msg)
        }
    }
}

static SECTION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "section"]));
static SECTION_HEADER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "sectionHeader"]));
static ATTR_INSTANCE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "attrInstance"]));
static ATTR_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "attrKind"]));
static ATTR_SIMPLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Attr", "simple"]));
static NULL: LeanLazy<Name> = LeanLazy::new(|| name_of(&["null"]));
static EXPOSE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["expose"]));

/// `getMainModule` in `CommandElabM` (its `MonadQuotation` instance): the quotation context's
/// module, else the environment's main module.
fn quot_main_module(m: &mut CommandM<'_>) -> Name {
    use lean_types::lean::elab::command::ContextApi as _;
    match m.ctx().quot_context_q().get() {
        Some(n) => n.clone(),
        None => m.with_state(|s| crate::env::environment::main_module(s.env())),
    }
}

/// The `$[x]?` part of a quotation pattern at `stx[i]`: none when absent, `stx[i][j]` when it is
/// a null node of `n` arguments, else unsupported syntax.
fn opt_part(stx: &Syntax, i: u64, n: u64, j: u64) -> core::result::Result<Option<Syntax>, ()> {
    let a = arg(stx, i);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
        return Ok(None);
    }
    if slean_init::core_data::init::prelude::syntax_matches_null(a.clone(), &Nat::from_u64(n)) {
        return Ok(Some(arg(&a, j)));
    }
    Err(())
}

/// `throwUnsupportedSyntax` in `CommandElabM`.
fn throw_unsupported<T>() -> CommandResult<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `elabSection stx`: `section` (optionally named, `@[expose]`, `public`, `noncomputable`,
/// `meta`) opens its scopes.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.section",
    decl = "Lean.Elab.Command.elabSection",
    lean_src = "Lean/Elab/BuiltinCommand.lean:75",
    range = "75:34-79:54",
    selection = "75:38-75:49"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabSection", boxed)]
pub fn elab_section(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_types::init::prelude::SyntaxApi as _;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), SECTION.get()) {
        return throw_unsupported();
    }
    let hdr = arg(&stx, 0);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(hdr.clone(), SECTION_HEADER.get()) {
        return throw_unsupported();
    }
    let Ok(exp_tk) = opt_part(&hdr, 0, 3, 1) else {
        return throw_unsupported();
    };
    let Ok(public_tk) = opt_part(&hdr, 1, 1, 0) else {
        return throw_unsupported();
    };
    let Ok(nc_tk) = opt_part(&hdr, 2, 1, 0) else {
        return throw_unsupported();
    };
    let Ok(meta_tk) = opt_part(&hdr, 3, 1, 0) else {
        return throw_unsupported();
    };
    let header_q = slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(&stx, 2));
    let attrs: List<TSyntax> = if exp_tk.is_some() {
        // `(Parser.Term.attrInstance| expose)`
        let r = crate::elab::command::get_ref(m)?;
        let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
        let scope = crate::elab::command::get_curr_macro_scope(m)?;
        let main_module = quot_main_module(m);
        let empty = Syntax::node(info.clone(), NULL.get().clone(), lean_obj::LArray::new());
        let kind = slean_init::core_data::init::prelude::syntax_node1(
            info.clone(),
            ATTR_KIND.get().clone(),
            empty.clone(),
        );
        let raw =
            slean_init::core_data::init::prelude::string_to_raw_substring(LString::new("expose"));
        let id = Syntax::ident(
            info.clone(),
            raw,
            slean_init::core_data::init::prelude::add_macro_scope(
                main_module,
                EXPOSE.get().clone(),
                scope,
            ),
            List::nil(),
        );
        let simple = slean_init::core_data::init::prelude::syntax_node2(
            info.clone(),
            ATTR_SIMPLE.get().clone(),
            id,
            empty,
        );
        let inst = slean_init::core_data::init::prelude::syntax_node2(
            info,
            ATTR_INSTANCE.get().clone(),
            kind,
            simple,
        );
        List::cons(TSyntax::from_obj(inst.into_obj()), List::nil())
    } else {
        List::nil()
    };
    match header_q.get() {
        Some(header) => add_scopes(
            m,
            slean_init::core_data::init::prelude::syntax_get_id(header),
            false,
            nc_tk.is_some(),
            public_tk.is_some(),
            meta_tk.is_some(),
            attrs,
        ),
        None => {
            let ns = get_scope(m)?.curr_namespace().clone();
            add_scope(
                m,
                false,
                LString::new(""),
                ns,
                nc_tk.is_some(),
                public_tk.is_some(),
                meta_tk.is_some(),
                attrs,
            )
        }
    }
}

static END: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "end"]));
static COMMAND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["command"]));

fn sm(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn compose(
    a: lean_types::lean::message::MessageData,
    b: lean_types::lean::message::MessageData,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::MessageDataApi as _;
    lean_types::lean::message::MessageData::compose(a, b)
}

/// `(end $(mkIdent name))`, or `(end)` without a name, at the current reference.
fn end_quote(m: &mut CommandM<'_>, name: Option<&Name>) -> CommandResult<Syntax> {
    use lean_types::init::prelude::SyntaxApi as _;
    let r = crate::elab::command::get_ref(m)?;
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let empty = Syntax::node(info.clone(), NULL.get().clone(), lean_obj::LArray::new());
    let atom = Syntax::atom(info.clone(), LString::new("end"));
    let opt = match name {
        Some(n) => slean_init::core_data::init::prelude::syntax_node2(
            info.clone(),
            NULL.get().clone(),
            Syntax::from_obj(
                slean_init::core_data::init::meta::defs::mk_ident(n.clone()).into_obj(),
            ),
            empty,
        ),
        None => empty,
    };
    Ok(slean_init::core_data::init::prelude::syntax_node2(
        info,
        END.get().clone(),
        atom,
        opt,
    ))
}

/// The hint suggestion a command syntax coerces to (`Hint.Suggestion` of a `TSyntax `command`).
fn command_suggestion(stx: Syntax) -> lean_types::lean::meta::hint::Suggestion {
    use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi as _};
    use lean_types::lean::meta::try_this::{
        Suggestion as TrySuggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    let text = SuggestionText::tsyntax(COMMAND.get().clone(), TSyntax::from_obj(stx.into_obj()));
    let s = TrySuggestion::mk(
        text,
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
        LOption::none(),
    );
    Suggestion::mk(s, LOption::none(), LOption::none(), DiffGranularity::Auto)
}

/// `liftCoreM <| MessageData.hint msg suggestions (codeActionPrefix? := some prefix)`.
fn lift_hint(
    m: &mut CommandM<'_>,
    msg: lean_types::lean::message::MessageData,
    suggestions: Vec<lean_types::lean::meta::hint::Suggestion>,
    prefix: &str,
) -> CommandResult<lean_types::lean::message::MessageData> {
    use lean_obj::Value as _;
    let suggestions = lean_obj::Shared::new(lean_obj::LArray::from_vec(suggestions));
    let prefix = lean_obj::Shared::new(LString::new(prefix));
    let msg = lean_obj::Shared::new(msg);
    let k = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::CoreFamily>(
        0,
        move |m, _| {
            crate::meta::hint::exports::message_data_hint(
                m,
                msg.get().clone(),
                suggestions.get(),
                LOption::none(),
                LOption::some(prefix.get().clone()),
                false,
            )
            .map(|d| d.into_obj())
            .map_err(|e| e.into_obj())
        },
    );
    ::lean_obj::retype_result(crate::elab::command::lift_core_m(m, k.into_obj()))
}

/// `throwError msg` in `CommandElabM`.
fn throw_msg<T>(
    m: &mut CommandM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> CommandResult<T> {
    crate::elab::command::throw_error_spec(m, msg)
        .map(|_| unreachable!("throwError returns no value"))
}

/// `throwMissingName name`: `end` without the current scope's name, with the hint adding it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.throwMissingName",
    boxed
)]
pub fn throw_missing_name(m: &mut CommandM<'_>, name: Name) -> CommandResult<()> {
    let stx = end_quote(m, Some(&name))?;
    let hint_msg = compose(
        compose(
            sm("To end the current scope `"),
            crate::data::vocab::message::message_of_name(name.clone()),
        ),
        sm("`, specify its name:"),
    );
    let hint = lift_hint(
        m,
        hint_msg,
        vec![command_suggestion(stx)],
        "Add scope name: ",
    )?;
    let msg = compose(
        compose(
            compose(
                sm("Missing name after `end`: Expected the current scope name `"),
                crate::data::vocab::message::message_of_name(name),
            ),
            sm("`"),
        ),
        hint,
    );
    throw_msg(m, msg)
}

/// `(end $(mkIdent name))` / `(end)` at reference `r`.
fn end_quote_at(r: &Syntax, name: Option<&Name>) -> Syntax {
    use lean_types::init::prelude::SyntaxApi as _;
    let info = slean_init::core_data::init::prelude::source_info_from_ref(r, false);
    let empty = Syntax::node(info.clone(), NULL.get().clone(), lean_obj::LArray::new());
    let atom = Syntax::atom(info.clone(), LString::new("end"));
    let opt = match name {
        Some(n) => slean_init::core_data::init::prelude::syntax_node2(
            info.clone(),
            NULL.get().clone(),
            Syntax::from_obj(
                slean_init::core_data::init::meta::defs::mk_ident(n.clone()).into_obj(),
            ),
            empty,
        ),
        None => empty,
    };
    slean_init::core_data::init::prelude::syntax_node2(info, END.get().clone(), atom, opt)
}

/// `MessageData.hint msg suggestions (codeActionPrefix? := some prefix)` in `CoreM`.
fn core_hint(
    m: &mut lean_types::monad::CoreM<'_>,
    msg: lean_types::lean::message::MessageData,
    suggestions: Vec<lean_types::lean::meta::hint::Suggestion>,
    prefix: &str,
) -> CommandResult<lean_types::lean::message::MessageData> {
    crate::meta::hint::exports::message_data_hint(
        m,
        msg,
        &lean_obj::LArray::from_vec(suggestions),
        LOption::none(),
        LOption::some(LString::new(prefix)),
        false,
    )
}

/// `liftCoreM x` with a Rust body.
fn lift_core_r<T: lean_obj::Value + 'static>(
    m: &mut CommandM<'_>,
    f: impl Fn(&mut lean_types::monad::CoreM<'_>) -> CommandResult<T> + Send + Sync + 'static,
) -> CommandResult<T> {
    use lean_obj::Value as _;
    let k = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::CoreFamily>(
        0,
        move |m, _| f(m).map(|d| d.into_obj()).map_err(|e| e.into_obj()),
    );
    crate::elab::command::lift_core_m_as::<T>(m, k.into_obj())
}

/// `mkSingleScopeReplacementHint? scopes`: with one active scope, the hint replacing the name
/// after `end` by that scope's name.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.mkSingleScopeReplacementHint?",
    boxed
)]
pub fn mk_single_scope_replacement_hint_q(
    m: &mut lean_types::monad::CoreM<'_>,
    scopes: List<Scope>,
) -> CommandResult<LOption<lean_types::lean::message::MessageData>> {
    use lean_types::lean::core_m::ContextApi as _;
    if scopes.iter().count() != 2 {
        return Ok(LOption::none());
    }
    let len = Nat::from_u64(scopes.iter().count() as u64);
    let name = name_of_scopes(scopes, &len);
    let r = m.ctx().r#ref().clone();
    let stx = end_quote_at(&r, Some(&name));
    let msg = compose(
        compose(
            sm("Use current scope name `"),
            crate::data::vocab::message::message_of_name(name),
        ),
        sm("`:"),
    );
    Ok(LOption::some(core_hint(
        m,
        msg,
        vec![command_suggestion(stx)],
        "Replace scope name: ",
    )?))
}

/// `throwTooManyScopeComponents header scopes`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.throwTooManyScopeComponents",
    boxed
)]
pub fn throw_too_many_scope_components(
    m: &mut CommandM<'_>,
    header: Name,
    scopes: List<Scope>,
) -> CommandResult<()> {
    let sc = lean_obj::Shared::new(scopes.clone());
    let hint = lift_core_r(m, move |m| {
        let sc = sc.get();
        if let Some(hint) = mk_single_scope_replacement_hint_q(m, sc.clone())?.get() {
            return Ok(hint.clone());
        }
        let len = Nat::from_u64(sc.iter().count() as u64);
        let scopes_name = name_of_scopes(sc.clone(), &len);
        Ok(crate::data::vocab::message::message_hint_prime(compose(
            compose(
                sm("The name after `end` must be `"),
                crate::data::vocab::message::message_of_name(scopes_name),
            ),
            sm("` or some suffix thereof"),
        )))
    })?;
    let msg = compose(
        compose(
            compose(
                sm("Invalid name after `end`: `"),
                crate::data::vocab::message::message_of_name(header),
            ),
            sm("` contains too many components"),
        ),
        hint,
    );
    throw_msg(m, msg)
}

/// `throwScopeNameMismatch header scopes endSize`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.throwScopeNameMismatch",
    boxed
)]
pub fn throw_scope_name_mismatch(
    m: &mut CommandM<'_>,
    header: Name,
    scopes: List<Scope>,
    end_size: &Nat,
) -> CommandResult<()> {
    let corresponding = name_of_scopes(scopes.clone(), end_size);
    let len = Nat::from_u64(scopes.iter().count() as u64);
    let all_scopes = name_of_scopes(scopes.clone(), &len);
    let (sc, h, c, a) = (
        lean_obj::Shared::new(scopes.clone()),
        lean_obj::Shared::new(header.clone()),
        lean_obj::Shared::new(corresponding.clone()),
        lean_obj::Shared::new(all_scopes.clone()),
    );
    let help = lift_core_r(m, move |m| {
        let (sc, h, c, a) = (sc.get(), h.get(), c.get(), a.get());
        use lean_types::lean::core_m::ContextApi as _;
        if let Some(hint) = mk_single_scope_replacement_hint_q(m, sc.clone())?.get() {
            return Ok(hint.clone());
        }
        if let Some(suffix) = find_suffix_with_prefix(a.clone(), h.clone()).get().cloned() {
            let hint_msg = compose(
                compose(
                    compose(
                        compose(
                            sm("If you meant to end the outer scope(s) `"),
                            crate::data::vocab::message::message_of_name(h.clone()),
                        ),
                        sm("`, you must end all the intervening scopes `"),
                    ),
                    crate::data::vocab::message::message_of_name(suffix.clone()),
                ),
                sm("`:"),
            );
            let r = m.ctx().r#ref().clone();
            let stx = end_quote_at(&r, Some(&suffix));
            return core_hint(
                m,
                hint_msg,
                vec![command_suggestion(stx)],
                "Add intervening scopes: ",
            );
        }
        if c != a {
            return Ok(crate::data::vocab::message::message_note(compose(
                compose(
                    sm("The current scopes are `"),
                    crate::data::vocab::message::message_of_name(a.clone()),
                ),
                sm("`"),
            )));
        }
        Ok(crate::lean_globals::lean::message::NIL.get().clone())
    })?;
    let msg = compose(
        compose(
            compose(
                compose(
                    compose(
                        sm("Invalid name after `end`: Expected `"),
                        crate::data::vocab::message::message_of_name(corresponding),
                    ),
                    sm("`, but found `"),
                ),
                crate::data::vocab::message::message_of_name(header),
            ),
            sm("`"),
        ),
        help,
    );
    throw_msg(m, msg)
}

/// `throwUnnecessaryScopeName header`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.throwUnnecessaryScopeName",
    boxed
)]
pub fn throw_unnecessary_scope_name(m: &mut CommandM<'_>, header: Name) -> CommandResult<()> {
    let hint_msg = compose(
        compose(
            sm("Delete the name `"),
            crate::data::vocab::message::message_of_name(header.clone()),
        ),
        sm(
            "` to end the current unnamed scope; outer named scopes can then be closed using additional `end` command(s):",
        ),
    );
    let stx = end_quote(m, None)?;
    let hint = lift_hint(m, hint_msg, vec![command_suggestion(stx)], "Delete name: ")?;
    let msg = compose(
        compose(
            compose(
                sm("Unexpected name `"),
                crate::data::vocab::message::message_of_name(header),
            ),
            sm("` after `end`: The current section is unnamed"),
        ),
        hint,
    );
    throw_msg(m, msg)
}

/// `elabDocsToVerso stx`: each named declaration's docstring converted to Verso, then the
/// constant's info added (so the hover shows the new docstring).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.docs_to_verso",
    decl = "Lean.Elab.Command.elabDocsToVerso",
    lean_src = "Lean/Elab/BuiltinCommand.lean:291"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabDocsToVerso", boxed)]
pub fn elab_docs_to_verso(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let xs = slean_init::core_data::init::prelude::syntax_get_args(&arg(stx, 1));
    for x in xs.iter() {
        if slean_init::core_data::init::prelude::syntax_get_kind(x.clone()) != *IDENT_KIND.get() {
            continue;
        }
        let xi = lean_obj::Shared::new(x.clone());
        let decl_name: Name = lift_core_r(m, move |m| {
            crate::meta::reserved_name_action::realize_global_const_no_overload(m, xi.get().clone())
        })?;
        let (xr, dn) = (
            lean_obj::Shared::new(x.clone()),
            lean_obj::Shared::new(decl_name.clone()),
        );
        run_term_elab_m_r(m, move |m| {
            crate::elab::term::term_elab_m::with_ref(m, xr.get(), |m| {
                crate::doc::doc_string::add::make_doc_string_verso(m, dn.get().clone())
                    .map(|()| lean_obj::Obj::boxed(0))
            })
        })?;
        crate::elab::log::add_const_info(m, &x, &decl_name, LOption::none())?;
    }
    Ok(())
}

static IDENT_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["ident"]));

/// `failIfSucceeds x`: `x` must fail (its errors become infos, an exception is logged), else
/// "unexpected success".
#[lean_obj::lean_export("Lean.Elab.Command.failIfSucceeds", boxed)]
pub fn fail_if_succeeds(m: &mut CommandM<'_>, x: Obj) -> CommandResult<()> {
    use lean_types::lean::exception::{ExceptionApi as _, ExceptionView};
    // `resetMessages`
    let prev_messages = m.with_state(|s| s.messages().clone());
    m.state()
        .update(|s| s.with_messages(crate::lean_globals::lean::message::EMPTY.get().clone()));
    let restore = |m: &mut CommandM<'_>, prev: lean_types::lean::message::MessageLog| {
        m.state().update(move |s| {
            let msgs = crate::data::vocab::message::message_log_append(
                prev,
                crate::data::vocab::message::errors_to_infos(s.messages().clone()),
            );
            s.with_messages(msgs)
        });
    };
    let body = (|| -> CommandResult<bool> {
        run(m, &x)?;
        has_no_error_messages(m)
    })();
    let r: CommandResult<bool> = match body {
        Ok(b) => Ok(b),
        Err(ex) if crate::env::exception::is_interrupt(&ex) => Err(ex),
        Err(ex) => match ex.view() {
            ExceptionView::Error { .. } => crate::elab::log::log_exception(m, &ex).map(|_| false),
            ExceptionView::Internal { id, .. } => {
                let id = id.clone();
                match crate::env::internal_exception_id::get_name(&id) {
                    Ok(name) => crate::elab::log::log_error(
                        m,
                        crate::data::vocab::message::message_of_name(name),
                    )
                    .map(|_| false),
                    Err(e) => {
                        use lean_types::init::data::format::basic::FormatApi as _;
                        use lean_types::lean::elab::command::ContextApi as _;
                        let r = m.ctx().r#ref().clone();
                        let msg = crate::data::vocab::message::message_of_format(
                            lean_types::init::data::format::basic::Format::text(
                                slean_init::system::init::system::io_error::to_string(e),
                            ),
                        );
                        Err(lean_types::lean::exception::Exception::error(r, msg))
                    }
                }
            }
            _ => unreachable!("Exception has two constructors"),
        },
    };
    // `finally restoreMessages prevMessages`
    restore(m, prev_messages);
    if r? {
        return throw(m, "unexpected success");
    }
    Ok(())
}

/// `elabVersion`: `#version` logs Lean's version, the target and the platform.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.version",
    decl = "Lean.Elab.Command.elabVersion",
    lean_src = "Lean/Elab/BuiltinCommand.lean:612"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabVersion", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn elab_version(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    let mut target = slean_init::lean_globals::init::system::platform::TARGET
        .get()
        .clone();
    if target.as_str().is_empty() {
        target = LString::new("unknown");
    }
    let unit = || Obj::boxed(0);
    let mut platforms: Vec<&str> = Vec::new();
    if lean_types::externs::init::system::platform::get_is_windows(unit()) {
        platforms.push(" Windows");
    }
    if lean_types::externs::init::system::platform::get_is_osx(unit()) {
        platforms.push(" macOS");
    }
    let is_linux = lean_types::externs::init::system::platform::get_is_linux(unit());
    if is_linux {
        platforms.push(" Linux");
    }
    if lean_types::externs::init::system::platform::get_is_emscripten(unit()) {
        platforms.push(" Emscripten");
    }
    let head = compose(
        compose(
            sm("Lean "),
            crate::data::vocab::message_format::string_to_message_data_port(
                slean_init::core_data::init::meta::defs::version_string(),
            ),
        ),
        sm("\nTarget: "),
    );
    let msg = compose(
        compose(
            head,
            crate::data::vocab::message_format::string_to_message_data_port(target),
        ),
        sm(&platforms.concat()),
    );
    crate::elab::log::log_info(m, msg)?;
    Ok(())
}

/// `elabImport`: `import` after the header.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.import",
    decl = "Lean.Elab.Command.elabImport",
    lean_src = "Lean/Elab/BuiltinCommand.lean:491",
    range = "491:46-492:85",
    selection = "491:50-491:60"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabImport", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn elab_import(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    throw(
        m,
        "invalid 'import' command, it must be used in the beginning of the file",
    )
}

static ADD_DOC_STRING: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "addDocString"]));
static DOC_COMMENT: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "docComment"]));

/// `elabAddDeclDoc stx`: `/-- doc -/ add_decl_doc id` adds a docstring to a declaration of this
/// module that has none.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.addDocString",
    decl = "Lean.Elab.Command.elabAddDeclDoc",
    lean_src = "Lean/Elab/BuiltinCommand.lean:475",
    range = "475:52-486:31",
    selection = "475:56-475:70"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabAddDeclDoc", boxed)]
pub fn elab_add_decl_doc(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), ADD_DOC_STRING.get()) {
        return throw_unsupported();
    }
    let doc = arg(&stx, 0);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(doc.clone(), DOC_COMMENT.get()) {
        return throw_unsupported();
    }
    let id = arg(&stx, 2);
    let idc = lean_obj::Shared::new(id.clone());
    let decl_name: Name = lift_core_r(m, move |m| {
        crate::elab::info_tree::main::realize_global_const_no_overload_with_info(m, idc.get(), None)
    })?;
    let env = m.with_state(|s| s.env().clone());
    if crate::env::environment::get_module_idx_for_q(&env, &decl_name)
        .get()
        .is_some()
    {
        return throw(
            m,
            "invalid 'add_decl_doc', declaration is in an imported module",
        );
    }
    throw_if_has_doc_string(m, &decl_name)?;

    if crate::elab::log::find_declaration_ranges_core_q(m, &decl_name)
        .get()
        .is_none()
    {
        crate::elab::log::add_declaration_ranges_from_syntax(m, decl_name.clone(), &stx, &id);
    }
    let doc = lean_obj::Shared::new(TSyntax::from_obj(doc.into_obj()));
    let decl_name = lean_obj::Shared::new(decl_name);
    run_term_elab_m_r(m, move |m| {
        crate::doc::doc_string::add::add_doc_string(
            m,
            decl_name.get().clone(),
            slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::new()),
            doc.get().clone(),
        )
        .map(|()| lean_obj::Obj::boxed(0))
    })?;
    Ok(())
}

/// `elabDeprecatedSyntaxReplacement kind alts` (private): the `Lean.Macro` definition (`public meta
/// def`, under an `aux_def` name) computing the replacement of syntax of the deprecated kind `kind`
/// from `deprecated_syntax`'s alternatives (a single identifier or `_` pattern, else quotation
/// patterns as in `macro_rules`); its name.
fn elab_deprecated_syntax_replacement(
    m: &mut CommandM<'_>,
    kind: &Name,
    alts: &[Syntax],
) -> CommandResult<Name> {
    let r = slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(
        alts.to_vec(),
    ));
    with_ref_cmd(m, &r, |m| {
        let term = |k: &str| crate::elab::options::name_of(&["Lean", "Parser", "Term", k]);
        // `(matchAltExpr| | $pat:term => $rhs)`: the alternative's single pattern and its
        // right-hand side
        let single_pat = |alt: &Syntax| {
            let a1 = arg(alt, 1);
            let ok = slean_init::core_data::init::prelude::syntax_is_of_kind(
                alt.clone(),
                &term("matchAlt"),
            ) && slean_init::core_data::init::prelude::syntax_matches_null(
                a1.clone(),
                &lean_obj::Nat::small(1),
            ) && slean_init::core_data::init::prelude::syntax_matches_null(
                arg(&a1, 0),
                &lean_obj::Nat::small(1),
            );
            ok.then(|| (arg(&arg(&a1, 0), 0), arg(alt, 3)))
        };
        let catch_all_alt_q = match alts {
            [alt] => single_pat(alt).filter(|(pat, _)| {
                slean_init::core_data::init::prelude::syntax_is_ident(pat)
                    || slean_init::core_data::init::prelude::syntax_is_of_kind(
                        pat.clone(),
                        &term("hole"),
                    )
            }),
            _ => None,
        };
        let body = match catch_all_alt_q {
            // `(fun $pat:term => $rhs)`
            Some((pat, rhs)) => {
                let q = crate::elab::macro_arg_util::command_quot(m);
                q.node(
                    term("fun"),
                    vec![
                        q.atom("fun"),
                        q.node(
                            term("basicFun"),
                            vec![q.null(vec![pat]), q.null(vec![]), q.atom("=>"), rhs],
                        ),
                    ],
                )
            }
            None => {
                for alt in alts {
                    if let Some((pat, _)) = single_pat(alt)
                        && !crate::data::vocab::syntax::is_quot(&pat)
                    {
                        return crate::elab::syntax::throw_error_at_cmd(
                            m,
                            &pat,
                            sm(
                                "invalid deprecated_syntax alternative, expected a syntax quotation pattern or a single identifier or `_` pattern",
                            ),
                        );
                    }
                }
                crate::elab::macro_rules::mk_macro_rules_fun(m, "deprecated_syntax", kind, alts)?
            }
        };
        let id = crate::elab::aux_def::mk_aux_def_name(
            m,
            slean_init::core_data::init::prelude::name_append(
                crate::elab::options::name_of(&["deprecatedSyntax"]),
                kind.clone(),
            ),
        )?;
        crate::elab::macro_rules::cmd_with_exporting(m, true, |m| {
            use lean_types::init::prelude::{PreresolvedApi as _, TSyntaxApi as _};
            // `(public meta def $(mkIdentFrom (← getRef) id):ident : Lean.Macro := $body)`
            let r = crate::elab::command::get_ref(m)?;
            let ident =
                slean_init::core_data::init::meta::defs::mk_ident_from(&r, id.clone(), false)
                    .raw()
                    .clone();
            let q = crate::elab::macro_arg_util::command_quot(m);
            let cmd = |k: &str| crate::elab::options::name_of(&["Lean", "Parser", "Command", k]);
            let macro_name = crate::elab::options::name_of(&["Lean", "Macro"]);
            let macro_ty = q.ident_pre(
                "Lean.Macro",
                macro_name.clone(),
                vec![
                    lean_types::init::prelude::Preresolved::decl(
                        macro_name.clone(),
                        lean_types::List::nil(),
                    ),
                    lean_types::init::prelude::Preresolved::namespace(macro_name),
                ],
            );
            let modifiers = q.node(
                cmd("declModifiers"),
                vec![
                    q.null(vec![]),
                    q.null(vec![]),
                    q.null(vec![q.node(cmd("public"), vec![q.atom("public")])]),
                    q.null(vec![]),
                    q.null(vec![q.node(cmd("meta"), vec![q.atom("meta")])]),
                    q.null(vec![]),
                    q.null(vec![]),
                ],
            );
            let definition = q.node(
                cmd("definition"),
                vec![
                    q.atom("def"),
                    q.node(cmd("declId"), vec![ident, q.null(vec![])]),
                    q.node(
                        cmd("optDeclSig"),
                        vec![
                            q.null(vec![]),
                            q.null(vec![q.node(term("typeSpec"), vec![q.atom(":"), macro_ty])]),
                        ],
                    ),
                    q.node(
                        cmd("declValSimple"),
                        vec![
                            q.atom(":="),
                            body,
                            q.node(
                                crate::elab::options::name_of(&[
                                    "Lean",
                                    "Parser",
                                    "Termination",
                                    "suffix",
                                ]),
                                vec![q.null(vec![]), q.null(vec![])],
                            ),
                            q.null(vec![]),
                        ],
                    ),
                    q.null(vec![]),
                ],
            );
            let decl = q.node(cmd("declaration"), vec![modifiers, definition]);
            crate::elab::command::elab_command(m, decl)
        })?;
        let ns = get_scope(m)?.curr_namespace().clone();
        let decl_name = slean_init::core_data::init::prelude::name_append(ns, id);
        let env = m.with_state(|s| s.env().clone());
        // Elaboration and compilation errors of the alternatives have already been reported
        let Some(info) = crate::env::environment::find_q(env.clone(), decl_name.clone(), false)
            .get()
            .cloned()
        else {
            return crate::core::rt::monad_env::throw_abort_command();
        };
        let synthetic_sorry = crate::data::vocab::declaration::value_q(info.clone(), false)
            .get()
            .is_some_and(crate::data::util::sorry::has_synthetic_sorry);
        if synthetic_sorry
            || crate::compiler_ir::compiler::ir::compiler_m::has_compile_error(
                env.clone(),
                decl_name.clone(),
            )
        {
            return crate::core::rt::monad_env::throw_abort_command();
        }
        if crate::compiler_ir::compiler::ir::compiler_m::get_sorry_dep(env, decl_name.clone())
            .get()
            .is_some()
        {
            return crate::elab::log::throw_error(
                m,
                sm("invalid deprecated_syntax alternatives, they must not use `sorry`"),
            );
        }
        // Section variables used by the alternatives become parameters of the definition
        use lean_types::lean::declaration::ConstantValApi as _;
        if !crate::data::vocab::expr::is_const_of(
            crate::data::vocab::declaration::to_constant_val(&info).r#type(),
            &crate::elab::options::name_of(&["Lean", "Macro"]),
        ) {
            return crate::elab::log::throw_error(
                m,
                sm(
                    "invalid deprecated_syntax alternatives, they must not refer to section variables",
                ),
            );
        }
        Ok(decl_name)
    })
}

/// `elabDeprecatedSyntax stx`: `deprecated_syntax kind "text"? (since := "...")? (=> alts)?`
/// records the kind's deprecation (warning when `since` is missing) and its replacement, if any.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.deprecatedSyntax",
    decl = "Lean.Elab.Command.elabDeprecatedSyntax",
    lean_src = "Lean/Elab/BuiltinCommand.lean:777"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabDeprecatedSyntax", boxed)]
pub fn elab_deprecated_syntax(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    use lean_types::lean::elab::deprecated_syntax::basic::{
        SyntaxDeprecationEntry, SyntaxDeprecationEntryApi as _,
    };
    let stx = stx.clone();
    let id = arg(&stx, 1);
    let ns = get_scope(m)?.curr_namespace().clone();
    let k = lean_obj::Shared::new(slean_init::core_data::init::prelude::syntax_get_id(&id));
    let ns = lean_obj::Shared::new(ns);
    let kind: Name = lift_core_r(m, move |m| {
        crate::elab::log::check_syntax_node_kind_at_namespaces(m, k.get(), ns.get())
    })?;
    let str_lit = |s: &Syntax| slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(s);
    let a2 = arg(&stx, 2);
    let text_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&a2) {
        LOption::none()
    } else {
        str_lit(&arg(&a2, 0))
    };
    let a3 = arg(&stx, 3);
    let since_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&a3) {
        LOption::none()
    } else {
        str_lit(&arg(&a3, 3))
    };
    if since_q.get().is_none() {
        let s = lean_obj::Shared::new(slean_init::core_data::init::prelude::mk_null_node(
            lean_obj::LArray::from_vec(
                slean_init::core_data::init::prelude::syntax_get_args(&stx)
                    .iter()
                    .take(4)
                    .cloned()
                    .collect(),
            ),
        ));
        let hint: lean_types::lean::message::MessageData = lift_core_r(m, move |m| {
            crate::elab::linter::deprecated::mk_since_hint(m, s.get().clone())
        })?;
        let msg = compose(
            sm(
                "`deprecated_syntax` should specify the date or library version at which the deprecation was introduced, using `(since := \"...\")`",
            ),
            hint,
        );
        crate::elab::log::log_warning(m, msg)?;
    }
    let a4 = arg(&stx, 4);
    let replacement_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&a4) {
        None
    } else {
        let alts: Vec<Syntax> =
            slean_init::core_data::init::prelude::syntax_get_args(&arg(&arg(&a4, 0), 0))
                .iter()
                .cloned()
                .collect();
        Some(elab_deprecated_syntax_replacement(m, &kind, &alts)?)
    };
    let entry = SyntaxDeprecationEntry::mk(kind.clone(), text_q, since_q);
    m.state().update(move |s| {
        let env = crate::elab::deprecated_syntax::add_deprecation_entry(s.env().clone(), entry);
        s.with_env(env)
    });
    m.state().update(move |s| {
        let env = crate::elab::deprecated_syntax::add_replacement_entry(
            s.env().clone(),
            kind,
            LOption::from_option(replacement_q),
        );
        s.with_env(env)
    });
    Ok(())
}

/// The `MonadLift IO CommandElabM` conversion of an I/O error: an error at the current
/// reference with the error's text.
pub(crate) fn io_error_exception(
    m: &mut CommandM<'_>,
    e: lean_types::init::system::io_error::Error,
) -> lean_types::lean::exception::Exception {
    use lean_types::init::data::format::basic::FormatApi as _;
    use lean_types::lean::elab::command::ContextApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    let r = m.ctx().r#ref().clone();
    let msg = crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(
            slean_init::system::init::system::io_error::to_string(e),
        ),
    );
    lean_types::lean::exception::Exception::error(r, msg)
}

/// `elabDumpAsyncEnvState`: the environment's asynchronous state printed to stderr.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.dumpAsyncEnvState",
    decl = "Lean.Elab.Command.elabDumpAsyncEnvState",
    lean_src = "Lean/Elab/BuiltinCommand.lean:732"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabDumpAsyncEnvState", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn elab_dump_async_env_state(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    let env = m.with_state(|s| s.env().clone());
    let s = crate::env::environment::dbg_format_async_state(env);
    match slean_init::system::init::system::io::eprintln_aux(s) {
        Ok(_) => Ok(()),
        Err(e) => Err(io_error_exception(m, e)),
    }
}

/// `toString` of an array of names (`#[a, b]`, each `Name.toString` with escaping).
fn names_to_string(names: &[Name]) -> String {
    let parts: Vec<String> = names
        .iter()
        .map(|n| {
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
                .as_str()
                .to_string()
        })
        .collect();
    format!("#[{}]", parts.join(", "))
}

/// The line of `#show_deprecated_modules` for one deprecated module.
fn deprecated_module_line(
    mod_name: &Name,
    message_q: &LOption<LString>,
    imports: &lean_obj::LArray<lean_types::lean::setup::Import>,
) -> String {
    use lean_types::lean::setup::ImportApi as _;
    let msg = match message_q.get() {
        Some(s) => format!("message '{}'", s.as_str()),
        None => "no message".to_string(),
    };
    let init = name_of(&["Init"]);
    let replacements: Vec<Name> = imports
        .iter()
        .filter(|i| *i.module() != init)
        .map(|i| i.module().clone())
        .collect();
    format!(
        "'{}' deprecates to\n{}\nwith {}\n",
        slean_init::core_data::init::data::to_string::name::name_to_string(mod_name.clone(), true)
            .as_str(),
        names_to_string(&replacements),
        msg
    )
}

/// Elaborate `#show_deprecated_modules`, displaying all deprecated modules.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.showDeprecatedModules",
    decl = "Lean.Elab.Command.elabShowDeprecatedModules",
    lean_src = "Lean/Elab/BuiltinCommand.lean:754",
    doc
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabShowDeprecatedModules", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn elab_show_deprecated_modules(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    use lean_types::lean::deprecated_module::DeprecatedModuleEntryApi as _;
    use lean_types::lean::environment::{
        EnvExtensionApi as _, EnvironmentHeaderApi as _, ModuleDataApi as _,
        PersistentEnvExtensionApi as _,
    };
    let env = m.with_state(|s| s.env().clone());
    let mut parts: Vec<String> = vec!["Deprecated modules\n".to_string()];
    let header = crate::env::environment::header(&env);
    let names = lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header).clone();
    for (idx, mod_name) in names.iter().enumerate() {
        let i = Nat::from_u64(idx as u64);
        if let Some(entry) =
            crate::env::deprecated_module::get_deprecated_module_by_idx_q(&env, &i).get()
        {
            let data = match header.module_data().iter().nth(idx) {
                Some(d) => d.clone(),
                None => lean_types::externs::init::prelude::panic_core(
                    crate::lean_globals::lean::environment::INST_INHABITED_MODULE_DATA.get(),
                    LString::new("Error: index out of bounds"),
                ),
            };
            parts.push(deprecated_module_line(
                mod_name,
                entry.message_q(),
                data.imports(),
            ));
        }
    }
    let ext = <lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj> as lean_obj::Value>::cast_ref(
        crate::lean_globals::lean::deprecated_module::DEPRECATED_MODULE_EXT.get(),
    )
    .clone();
    let am = ext.to_env_extension().async_mode().clone();
    let st: LOption<lean_types::lean::deprecated_module::DeprecatedModuleEntry> =
        LOption::from_obj(crate::env::environment::persistent_get_state(
            lean_types::init::prelude::Inhabited::from_obj(LOption::<Obj>::none().into_obj()),
            &ext,
            env.clone(),
            &am,
            Name::anonymous(),
            false,
        ));
    if let Some(entry) = st.get() {
        let main = crate::env::environment::main_module(&env);
        let imports = crate::env::environment::imports(&env);
        parts.push(deprecated_module_line(&main, entry.message_q(), &imports));
    }
    let text = parts.join("\n");
    use lean_types::init::data::format::basic::FormatApi as _;
    let msg = crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(LString::new(&text)),
    );
    crate::elab::log::log_info(m, msg)?;
    Ok(())
}

static DEPRECATED_MODULE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "deprecated_module"]));

/// A `String` coerced to `MessageData` (`ofFormat (text s)`), as `logWarning "…"` does.
fn str_coe(s: &str) -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::FormatApi as _;
    crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(LString::new(s)),
    )
}

/// Elaborate `deprecated_module`, marking the current module as deprecated.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.deprecated_module",
    decl = "Lean.Elab.Command.elabDeprecatedModule",
    lean_src = "Lean/Elab/BuiltinCommand.lean:739",
    doc
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabDeprecatedModule", boxed)]
pub fn elab_deprecated_module(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_types::lean::deprecated_module::{
        DeprecatedModuleEntry, DeprecatedModuleEntryApi as _,
    };
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        DEPRECATED_MODULE.get(),
    ) {
        return throw_unsupported();
    }
    let Ok(msg_q) = opt_part(&stx, 1, 1, 0) else {
        return throw_unsupported();
    };
    let Ok(since_stx_q) = opt_part(&stx, 2, 5, 3) else {
        return throw_unsupported();
    };
    let get_string = |s: Syntax| {
        slean_init::core_data::init::meta::defs::tsyntax_get_string(&TSyntax::from_obj(
            s.into_obj(),
        ))
    };
    let message_q = LOption::from_option(msg_q.map(get_string));
    let since_q = LOption::from_option(since_stx_q.map(get_string));
    let env = m.with_state(|s| s.env().clone());
    let ext = <lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj> as lean_obj::Value>::cast_ref(
        crate::lean_globals::lean::deprecated_module::DEPRECATED_MODULE_EXT.get(),
    )
    .clone();
    let am = ext.to_env_extension().async_mode().clone();
    let st: LOption<Obj> = LOption::from_obj(crate::env::environment::persistent_get_state(
        lean_types::init::prelude::Inhabited::from_obj(LOption::<Obj>::none().into_obj()),
        &ext,
        env,
        &am,
        Name::anonymous(),
        false,
    ));
    if st.get().is_some() {
        crate::elab::log::log_warning(m, str_coe("module is already marked as deprecated"))?;
    }
    if since_q.get().is_none() {
        let s = lean_obj::Shared::new(stx.clone());
        let hint: lean_types::lean::message::MessageData = lift_core_r(m, move |m| {
            crate::elab::linter::deprecated::mk_since_hint(m, s.get().clone())
        })?;
        let msg = compose(
            sm(
                "`deprecated_module` should specify the date or library version at which the deprecation was introduced, using `(since := \"...\")`",
            ),
            hint,
        );
        crate::elab::log::log_warning(m, msg)?;
    }
    let entry = DeprecatedModuleEntry::mk(message_q, since_q);
    m.state().update(move |s| {
        let env = crate::env::deprecated_module::set_deprecated_module(
            LOption::some(entry),
            s.env().clone(),
        );
        s.with_env(env)
    });
    Ok(())
}

static CHECK_FAILURE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "check_failure"]));
static CHECK: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "check"]));

/// `elabCheckFailure stx`: `#check_failure term` must fail as `#check term`.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.check_failure",
    decl = "Lean.Elab.Command.elabCheckFailure",
    lean_src = "Lean/Elab/BuiltinCommand.lean:305",
    range = "305:40-308:31",
    selection = "305:44-305:60"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabCheckFailure", boxed)]
pub fn elab_check_failure(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::SyntaxApi as _;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), CHECK_FAILURE.get()) {
        return throw_unsupported();
    }
    let term = arg(&stx, 1);
    // `(#check $term)`
    let r = crate::elab::command::get_ref(m)?;
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let check_stx = slean_init::core_data::init::prelude::syntax_node2(
        info.clone(),
        CHECK.get().clone(),
        Syntax::atom(info, LString::new("#check")),
        term,
    );
    let check_stx = lean_obj::Shared::new(check_stx);
    let x = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _| {
            crate::elab::builtin_command::elab_check_core(m, false, check_stx.get().clone())
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    fail_if_succeeds(m, x.into_obj())
}

static IN_CMD: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "in"]));

/// `expandInCmd stx`: `cmd₁ in cmd₂` is `section cmd₁ end_local_scope 1 cmd₂ end`, at the `in`
/// token; `cmd₁` is `without_check_deprecated cmd₁` when `cmd₂` is a deprecated declaration.
#[lean_obj::builtin_macro(
    "Lean.Parser.Command.in",
    decl = "Lean.Elab.Command.expandInCmd",
    lean_src = "Lean/Elab/BuiltinCommand.lean:469",
    range = "469:42-473:47",
    selection = "469:46-469:57"
)]
#[lean_obj::lean_export("Lean.Elab.Command.expandInCmd", boxed)]
pub fn expand_in_cmd(
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
> {
    use lean_types::init::prelude::{
        ContextApi as _, ExceptionApi as _, ResultApi as _, SyntaxApi as _,
    };
    type R = lean_types::init::prelude::Result<
        lean_types::init::prelude::Exception,
        lean_types::init::prelude::State,
        Syntax,
    >;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), IN_CMD.get()) {
        return R::error(
            lean_types::init::prelude::Exception::unsupported_syntax(),
            st,
        );
    }
    let cmd1 = arg(&stx, 0);
    let tk = arg(&stx, 1);
    let cmd2 = arg(&stx, 2);
    let r = slean_init::core_data::init::prelude::replace_ref(&tk, ctx.r#ref());
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
    let node = |k: &Name, args: Vec<Syntax>| {
        Syntax::node(info.clone(), k.clone(), lean_obj::LArray::from_vec(args))
    };
    let atom = |s: &str| Syntax::atom(info.clone(), LString::new(s));
    // Like the body of a deprecated declaration, the commands in front of it may use deprecated
    // constants without a warning.
    let cmd1 = if is_deprecated_decl_syntax(&cmd2) {
        node(
            WITHOUT_CHECK_DEPRECATED.get(),
            vec![atom("without_check_deprecated"), cmd1],
        )
    } else {
        cmd1
    };
    let empty = node(NULL.get(), vec![]);
    let header = node(
        SECTION_HEADER.get(),
        vec![empty.clone(), empty.clone(), empty.clone(), empty.clone()],
    );
    let section = node(SECTION.get(), vec![header, atom("section"), empty.clone()]);
    let end_local = Syntax::from_obj(
        crate::grammar::command_hand::end_local_scope_syntax_entry(Nat::from_u64(1)).into_obj(),
    );
    let end = node(END.get(), vec![atom("end"), empty]);
    R::ok(
        node(NULL.get(), vec![section, cmd1, end_local, cmd2, end]),
        st,
    )
}

/// `typelessBinder? stx`: the identifiers and binder annotation of a binder without type
/// (`(x y)`, `{x}`, `⦃x⦄`, `[x]`).
#[lean_obj::lean_export("_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.typelessBinder?")]
pub fn typeless_binder_q(
    stx: Syntax,
) -> LOption<
    lean_types::Prod<
        lean_obj::LArray<TSyntax>,
        lean_types::Boxed<lean_types::lean::expr::BinderInfo>,
    >,
> {
    use lean_types::ProdApi as _;
    use lean_types::lean::expr::BinderInfo;
    let stx = &stx;
    let k = |parts: &[&str]| name_of(parts);
    let is = |s: &Syntax, n: &Name| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), n)
    };
    let null0 = |s: &Syntax| {
        slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::from_u64(0))
    };
    let some = |ids: lean_obj::LArray<Syntax>, bi: BinderInfo| {
        use lean_types::BoxedApi as _;
        let ids: lean_obj::LArray<TSyntax> = lean_obj::LArray::from_vec(
            ids.iter()
                .map(|s| TSyntax::from_obj(s.clone().into_obj()))
                .collect(),
        );
        LOption::some(lean_types::Prod::new(ids, lean_types::Boxed::new(bi)))
    };
    if is(stx, &k(&["Lean", "Parser", "Term", "explicitBinder"])) {
        if null0(&arg(stx, 2)) && null0(&arg(stx, 3)) {
            return some(
                slean_init::core_data::init::prelude::syntax_get_args(&arg(stx, 1)),
                BinderInfo::Default,
            );
        }
        return LOption::none();
    }
    if is(stx, &k(&["Lean", "Parser", "Term", "implicitBinder"])) {
        if null0(&arg(stx, 2)) {
            return some(
                slean_init::core_data::init::prelude::syntax_get_args(&arg(stx, 1)),
                BinderInfo::Implicit,
            );
        }
        return LOption::none();
    }
    if is(stx, &k(&["Lean", "Parser", "Term", "strictImplicitBinder"])) {
        if null0(&arg(stx, 2)) {
            return some(
                slean_init::core_data::init::prelude::syntax_get_args(&arg(stx, 1)),
                BinderInfo::StrictImplicit,
            );
        }
        return LOption::none();
    }
    if is(stx, &k(&["Lean", "Parser", "Term", "instBinder"])) {
        let id = arg(stx, 2);
        if null0(&arg(stx, 1)) && is(&id, IDENT_KIND.get()) {
            return some(
                lean_obj::LArray::from_vec(vec![id]),
                BinderInfo::InstImplicit,
            );
        }
        return LOption::none();
    }
    LOption::none()
}

/// `throwIfHasDocString declName` (Lean.DocString.Extension) in `CommandElabM`, its Rust caller's
/// monad: throws if the declaration has a Markdown or Verso docstring on this branch.
pub fn throw_if_has_doc_string(m: &mut CommandM<'_>, decl_name: &Name) -> CommandResult<()> {
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let env = m.with_state(|s| s.env().clone());
    let local = AsyncMode::local();
    let has = crate::env::typed::map_ext_contains(
        Inhabited::mk(lean_obj::LString::new("")),
        crate::lean_globals::lean::doc_string::extension::DOC_STRING_EXT.get(),
        env.clone(),
        decl_name.clone(),
        &local,
    ) || crate::env::env_extension::map_contains(
        Inhabited::mk(::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::doc_string::extension::INST_INHABITED_VERSO_DOC_STRING_DEFAULT
                .get()
                .clone(),
        ))),
        ::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(
            crate::lean_globals::lean::doc_string::extension::VERSO_DOC_STRING_EXT.get(),
        )),
        env,
        decl_name.clone(),
        &local,
    );
    if has {
        let msg = compose(
            compose(
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new("invalid doc string, declaration `"),
                ),
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            ),
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("` already has one"),
            ),
        );
        return throw_msg(m, msg);
    }
    Ok(())
}

static VARIABLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "variable"]));

/// `elabVariable stx`: `$[$_:visibility]? variable%$tk $binders*` — the binders (annotation
/// updates of earlier variables replaced) elaborated as a check, then added to the scope with
/// fresh hygienic names.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.variable",
    decl = "Lean.Elab.Command.elabVariable",
    lean_src = "Lean/Elab/BuiltinCommand.lean:229",
    range = "229:35-240:31",
    selection = "229:39-229:51"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabVariable", boxed)]
pub fn elab_variable(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Value as _};
    use lean_types::init::prelude::TSyntaxApi as _;
    use lean_types::lean::elab::command::scope::{Scope, ScopeApi as _};
    use lean_types::lean::elab::synthetic_m_vars::PostponeBehavior;
    use lean_types::monad::TermFamily;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), VARIABLE.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    // `$[$_:visibility]? variable%$tk $binders*`
    if opt_part(&stx, 0, 1, 0).is_err() {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let tk = arg(&stx, 1);
    let mut binders: Vec<TSyntax> = Vec::new();
    for b in slean_init::core_data::init::prelude::syntax_get_args(&arg(&stx, 2)).iter() {
        let r = replace_binder_annotation(m, TSyntax::mk(b.clone()))?;
        binders.extend(r.iter().cloned());
    }
    let raw: LArray<Syntax> = LArray::from_vec(binders.iter().map(|b| b.raw().clone()).collect());
    // Try to elaborate `binders` for sanity checking.
    let (tk, raw) = (lean_obj::Shared::new(tk), lean_obj::Shared::new(raw));
    run_term_elab_m_r(m, move |t| {
        let tk = tk.clone();
        let raw = raw.clone();
        let k = crate::elab::port_util::closure_monadic_fn::<TermFamily>(0, move |t, _| {
            let tk = tk.clone();
            let k = crate::elab::port_util::closure_monadic_fn::<TermFamily>(1, move |t, args| {
                let xs = LArray::<lean_types::lean::expr::Expr>::from_obj(
                    args.into_iter().next().expect("the binders' variables"),
                );
                let pos =
                    slean_init::core_data::init::prelude::syntax_get_tail_pos_q(tk.get(), true);
                crate::elab::term::term_elab_m::add_auto_bound_implicits(t, &xs, pos)
                    .map(|_| Obj::boxed(0))
                    .map_err(|e| e.into_obj())
            });
            let k = lean_obj::Shared::new(k.into_obj());
            let raw = raw.clone();
            let body = crate::elab::port_util::closure_monadic_fn::<TermFamily>(0, move |t, _| {
                crate::elab::binders::elab_binders(t, raw.get().clone(), k.get().clone())
                    .map_err(|e| e.into_obj())
            });
            crate::elab::term::term_elab_m::with_auto_bound_implicit(t, body.into_obj())
                .map_err(|e| e.into_obj())
        });
        crate::elab::synthetic_m_vars::with_synthesize_imp(t, k.into_obj(), PostponeBehavior::No)
    })?;
    for binder in binders {
        let ids = crate::elab::command::get_bracketed_binder_ids(m, binder.raw().clone())?;
        let mut uids: Vec<Name> = Vec::new();
        for id in ids.iter() {
            // `withFreshMacroScope (MonadQuotation.addMacroScope id)`
            let fresh = m.with_state(|s| s.next_macro_scope().clone());
            let next = fresh.add(&lean_obj::Nat::from_u64(1));
            m.state().update(|s| s.with_next_macro_scope(next));
            let main = quot_main_module(m);
            uids.push(slean_init::core_data::init::prelude::add_macro_scope(
                main,
                id.clone(),
                fresh,
            ));
        }
        let caps = vec![binder.into_obj(), LArray::from_vec(uids).into_obj()];
        let f = Closure::from_fn_with(caps, 1, |caps, mut args| {
            let s = Scope::from_obj(args.pop().expect("the scope"));
            let decls = s
                .var_decls()
                .clone()
                .push(TSyntax::from_obj(caps[0].clone()));
            let uids = LArray::<Name>::from_obj(caps[1].clone());
            let mut all: Vec<Name> = s.var_u_ids().iter().cloned().collect();
            all.extend(uids.iter().cloned());
            s.with_var_decls(decls)
                .with_var_u_ids(LArray::from_vec(all))
                .into_obj()
        });
        crate::elab::command::modify_scope(m, f.into_obj())?;
    }
    Ok(())
}

// `replaceBinderAnnotation` (private): `variable` commands that only change binder annotations.

static EXPLICIT_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "explicitBinder"]));
static IMPLICIT_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "implicitBinder"]));
static STRICT_IMPLICIT_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "strictImplicitBinder"]));
static INST_BINDER: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "instBinder"]));
static GROUP_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["group"]));
static NULL_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["null"]));

/// `containsId ids id`: some of `ids` is the identifier `id`.
fn contains_id_r(ids: &[Syntax], id: &Syntax) -> bool {
    slean_init::core_data::init::prelude::syntax_is_ident(id) && ids.iter().any(|x| same_id(x, id))
}

/// `a.getId == b.getId`.
fn same_id(a: &Syntax, b: &Syntax) -> bool {
    slean_rt::containers::name::quick_cmp(
        &slean_init::core_data::init::prelude::syntax_get_id(a),
        &slean_init::core_data::init::prelude::syntax_get_id(b),
    ) == std::cmp::Ordering::Equal
}

/// The binder syntax `( id : ty )`, `{ id : ty }`, `{{ id : ty }}` or `[ id : ty ]` (the type
/// optional except for the last), as `bracketedBinderF` quotes it.
fn mk_binder_syntax(
    info: &lean_types::init::prelude::SourceInfo,
    id: &Syntax,
    ty_q: Option<&Syntax>,
    bi: lean_types::lean::expr::BinderInfo,
) -> Syntax {
    use lean_types::init::prelude::SyntaxApi as _;
    use lean_types::lean::expr::BinderInfo;
    let atom = |s: &str| Syntax::atom(info.clone(), LString::new(s));
    let node = |k: &Name, args: Vec<Syntax>| {
        Syntax::node(info.clone(), k.clone(), lean_obj::LArray::from_vec(args))
    };
    let null = |args: Vec<Syntax>| node(NULL_KIND.get(), args);
    let opt_type = || match ty_q {
        Some(ty) => null(vec![atom(":"), ty.clone()]),
        None => null(vec![]),
    };
    match bi {
        BinderInfo::Default => node(
            EXPLICIT_BINDER.get(),
            vec![
                atom("("),
                null(vec![id.clone()]),
                opt_type(),
                null(vec![]),
                atom(")"),
            ],
        ),
        BinderInfo::Implicit => node(
            IMPLICIT_BINDER.get(),
            vec![atom("{"), null(vec![id.clone()]), opt_type(), atom("}")],
        ),
        BinderInfo::StrictImplicit => node(
            STRICT_IMPLICIT_BINDER.get(),
            vec![
                node(GROUP_KIND.get(), vec![atom("{"), atom("{")]),
                null(vec![id.clone()]),
                opt_type(),
                node(GROUP_KIND.get(), vec![atom("}"), atom("}")]),
            ],
        ),
        BinderInfo::InstImplicit => node(
            INST_BINDER.get(),
            vec![
                atom("["),
                null(vec![id.clone(), atom(":")]),
                ty_q.cloned().expect("an instance binder has a type"),
                atom("]"),
            ],
        ),
    }
}

/// A `bracketedBinderF` pattern: the identifiers, the type and the annotation, or `None`.
#[allow(clippy::type_complexity)]
fn binder_parts(
    stx: &Syntax,
) -> Option<(
    Vec<Syntax>,
    Option<Syntax>,
    lean_types::lean::expr::BinderInfo,
    Option<Syntax>,
)> {
    use lean_types::lean::expr::BinderInfo;
    let is = |k: &Name| slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k);
    let args_of = |s: &Syntax| -> Vec<Syntax> {
        slean_init::core_data::init::prelude::syntax_get_args(s)
            .iter()
            .cloned()
            .collect()
    };
    // `$[: $ty?]?` at `stx[i]`: absent, or `stx[i][1]` of a null node of two.
    let opt_ty = |i: u64| -> Option<Option<Syntax>> {
        let a = arg(stx, i);
        if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
            Some(None)
        } else if slean_init::core_data::init::prelude::syntax_matches_null(
            a.clone(),
            &Nat::from_u64(2),
        ) {
            Some(Some(arg(&a, 1)))
        } else {
            None
        }
    };
    if is(EXPLICIT_BINDER.get()) {
        let ids = args_of(&arg(stx, 1));
        let ty = opt_ty(2)?;
        let a = arg(stx, 3);
        let annot = if slean_init::core_data::init::meta::defs::syntax_is_none(&a) {
            None
        } else if slean_init::core_data::init::prelude::syntax_matches_null(
            a.clone(),
            &Nat::from_u64(1),
        ) {
            Some(arg(&a, 0))
        } else {
            return None;
        };
        Some((ids, ty, BinderInfo::Default, annot))
    } else if is(IMPLICIT_BINDER.get()) {
        Some((
            args_of(&arg(stx, 1)),
            opt_ty(2)?,
            BinderInfo::Implicit,
            None,
        ))
    } else if is(STRICT_IMPLICIT_BINDER.get()) {
        Some((
            args_of(&arg(stx, 1)),
            opt_ty(2)?,
            BinderInfo::StrictImplicit,
            None,
        ))
    } else if is(INST_BINDER.get()) {
        let a = arg(stx, 1);
        if !slean_init::core_data::init::prelude::syntax_matches_null(a.clone(), &Nat::from_u64(2))
        {
            return None;
        }
        Some((
            vec![arg(&a, 0)],
            Some(arg(stx, 2)),
            BinderInfo::InstImplicit,
            None,
        ))
    } else {
        None
    }
}

/// `replaceBinderAnnotation binder`: a `variable` binder without a type that only changes the
/// annotation of earlier variables updates them in the scope (the binder's other identifiers
/// returned as new binders); any other binder is returned as is.
#[lean_obj::lean_export(
    "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.replaceBinderAnnotation",
    boxed
)]
pub fn replace_binder_annotation(
    m: &mut CommandM<'_>,
    binder: TSyntax,
) -> CommandResult<lean_obj::LArray<TSyntax>> {
    use lean_obj::{LArray, Value as _};
    use lean_types::init::prelude::TSyntaxApi as _;
    use lean_types::lean::expr::BinderInfo;
    use lean_types::{BoxedApi as _, ProdApi as _};
    let Some(t) = typeless_binder_q(binder.raw().clone()).get().cloned() else {
        return Ok(LArray::from_vec(vec![binder]));
    };
    let mut binder_ids: Vec<Syntax> = t.fst().iter().map(|x| x.raw().clone()).collect();
    let binder_info = t.snd().get();
    let var_decls = get_scope(m)?.var_decls().clone();
    let mut var_decls_new: Vec<TSyntax> = Vec::new();
    let binder_ids_ini_size = binder_ids.len();
    let mut modified_var_decls = false;
    let msg =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    // Go through declarations in reverse to respect shadowing.
    let var_decls: Vec<TSyntax> = var_decls.iter().cloned().collect();
    for var_decl in var_decls.iter().rev() {
        let Some((ids, ty_q, binder_info_prime, annot_q)) = binder_parts(var_decl.raw()) else {
            var_decls_new.push(var_decl.clone());
            continue;
        };
        if annot_q.is_some() {
            for binder_id in &binder_ids {
                if contains_id_r(&ids, binder_id) {
                    return throw_error_at(
                        m,
                        binder_id,
                        msg(
                            "cannot update binder annotation of variables with default values/tactics",
                        ),
                    );
                }
            }
        }
        if binder_info == binder_info_prime {
            // No update: ensure there is no redundant annotation.
            for binder_id in &binder_ids {
                if contains_id_r(&ids, binder_id) {
                    return throw_error_at(m, binder_id, msg("redundant binder annotation update"));
                }
            }
            var_decls_new.push(var_decl.clone());
        } else if binder_ids.iter().all(|b| !contains_id_r(&ids, b)) {
            // `binderIds` and `ids` are disjoint.
            var_decls_new.push(var_decl.clone());
        } else {
            let r = crate::elab::command::get_ref(m)?;
            let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
            let mk = |m: &mut CommandM<'_>,
                      id: &Syntax,
                      bi: BinderInfo|
             -> CommandResult<TSyntax> {
                if bi == BinderInfo::InstImplicit && ty_q.is_none() {
                    let text = compose(
                        compose(
                            msg("cannot update binder annotation of variable `"),
                            crate::data::vocab::message_format::of_syntax(id.clone()),
                        ),
                        msg(
                            "` to instance implicit:\nvariable was originally declared without an explicit type",
                        ),
                    );
                    return throw_error_at(m, binder.raw(), text);
                }
                Ok(TSyntax::mk(mk_binder_syntax(&info, id, ty_q.as_ref(), bi)))
            };
            for id in ids.iter().rev() {
                let idx = binder_ids.iter().position(|b| {
                    slean_init::core_data::init::prelude::syntax_is_ident(b) && same_id(b, id)
                });
                if let Some(idx) = idx {
                    binder_ids.remove(idx);
                    modified_var_decls = true;
                    let new_binder = mk(m, id, binder_info)?;
                    if binder_info == BinderInfo::InstImplicit {
                        // Elaborate the new binder, to make sure it is valid as instance implicit.
                        if let Err(e) = check_inst_binder(m, new_binder.raw().clone()) {
                            if crate::env::exception::is_interrupt(&e) {
                                return Err(e);
                            }
                            let text = compose(
                                compose(
                                    compose(
                                        msg("cannot update binder annotation of variable `"),
                                        crate::data::vocab::message_format::of_syntax(id.clone()),
                                    ),
                                    msg("` to instance implicit:\n"),
                                ),
                                crate::env::exception::to_message_data(e),
                            );
                            return throw_error_at(m, binder.raw(), text);
                        }
                    }
                    var_decls_new.push(mk(m, id, binder_info)?);
                } else {
                    var_decls_new.push(mk(m, id, binder_info_prime)?);
                }
            }
        }
    }
    if modified_var_decls {
        use lean_types::lean::elab::command::scope::Scope;
        let decls: LArray<TSyntax> = LArray::from_vec(var_decls_new.into_iter().rev().collect());
        let f = lean_obj::closure::Closure::from_fn_with(
            vec![decls.into_obj()],
            1,
            |caps, mut args| {
                let s = Scope::from_obj(args.pop().expect("the scope"));
                s.with_var_decls(LArray::from_obj(caps[0].clone()))
                    .into_obj()
            },
        );
        crate::elab::command::modify_scope(m, f.into_obj())?;
    }
    if binder_ids.len() != binder_ids_ini_size {
        // `binderIds.mapM`: an instance-implicit binder has no typeless form, so a remaining
        // identifier is unsupported syntax (none remaining is no binder).
        if binder_info == BinderInfo::InstImplicit && !binder_ids.is_empty() {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        }
        let r = crate::elab::command::get_ref(m)?;
        let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
        Ok(LArray::from_vec(
            binder_ids
                .iter()
                .map(|b| TSyntax::mk(mk_binder_syntax(&info, b, None, binder_info)))
                .collect(),
        ))
    } else {
        Ok(LArray::from_vec(vec![binder]))
    }
}

/// `runTermElabM fun _ => Term.withSynthesize <| Term.withAutoBoundImplicit <| Term.elabBinder
/// newBinder fun _ => pure ()`.
fn check_inst_binder(m: &mut CommandM<'_>, new_binder: Syntax) -> CommandResult<()> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::synthetic_m_vars::PostponeBehavior;
    use lean_types::monad::TermFamily;
    let new_binder = lean_obj::Shared::new(new_binder);
    run_term_elab_m_r(m, move |t| {
        let nb = new_binder.clone();
        let k = crate::elab::port_util::closure_monadic_fn::<TermFamily>(0, move |t, _| {
            let nb = nb.clone();
            let body = crate::elab::port_util::closure_monadic_fn::<TermFamily>(0, move |t, _| {
                let cont = crate::elab::port_util::closure_monadic_fn::<TermFamily>(1, |_, _| {
                    Ok(Obj::boxed(0))
                });
                crate::elab::binders::elab_binders(
                    t,
                    lean_obj::LArray::from_vec(vec![nb.get().clone()]),
                    cont.into_obj(),
                )
                .map_err(|e| e.into_obj())
            });
            crate::elab::term::term_elab_m::with_auto_bound_implicit(t, body.into_obj())
                .map_err(|e| e.into_obj())
        });
        crate::elab::synthetic_m_vars::with_synthesize_imp(t, k.into_obj(), PostponeBehavior::No)
    })
    .map(drop)
}

static OMIT: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "omit"]));

/// An `omit` target: a variable's user name, or an instance type to match.
enum OmitTarget {
    Name(Name),
    Type(lean_types::lean::expr::Expr),
}

/// `runTermElabM fun vars => f vars` in `CommandElabM`, `f` given the section variables.
fn run_term_elab_m_vars(
    m: &mut CommandM<'_>,
    f: impl Fn(
        &mut lean_types::monad::TermM<'_>,
        lean_obj::LArray<lean_types::lean::expr::Expr>,
    ) -> CommandResult<Obj>
    + Send
    + Sync
    + 'static,
) -> CommandResult<Obj> {
    use lean_obj::Value as _;
    let k = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let vars = lean_obj::LArray::<lean_types::lean::expr::Expr>::from_obj(
                args.into_iter().next().expect("the section variables"),
            );
            f(m, vars).map_err(|e| e.into_obj())
        },
    );
    crate::elab::command::run_term_elab_m(m, k.into_obj())
}

/// `elabOmit stx`: `omit $omits*` — each omit (an identifier, `[x : _]` or an instance type
/// `[ty]`) matched against the section variables, which leave the scope's included variables.
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.omit",
    decl = "Lean.Elab.Command.elabOmit",
    lean_src = "Lean/Elab/BuiltinCommand.lean:569"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabOmit", boxed)]
pub fn elab_omit(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Value as _};
    use lean_types::lean::elab::command::scope::Scope;
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), OMIT.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let omits: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&arg(&stx, 1))
        .iter()
        .cloned()
        .collect();
    let omits = lean_obj::Shared::new(LArray::from_vec(omits));
    let omitted = run_term_elab_m_vars(m, move |t, vars| {
        let omits: Vec<Syntax> = omits.get().iter().cloned().collect();
        omitted_vars(t, &omits, &vars).map(|v| LArray::from_vec(v).into_obj())
    })?;
    let f = Closure::from_fn_with(vec![omitted], 1, |caps, mut args| {
        let omitted = LArray::<Name>::from_obj(caps[0].clone());
        let s = Scope::from_obj(args.pop().expect("the scope"));
        let mut all: Vec<Name> = s.omitted_vars().iter().cloned().collect();
        all.extend(omitted.iter().cloned());
        let included: Vec<Name> = s
            .included_vars()
            .iter()
            .filter(|v| {
                !omitted.iter().any(|o| {
                    slean_rt::containers::name::quick_cmp(o, v) == std::cmp::Ordering::Equal
                })
            })
            .cloned()
            .collect();
        s.with_omitted_vars(lean_types::List::from_vec(all))
            .with_included_vars(lean_types::List::from_vec(included))
            .into_obj()
    });
    crate::elab::command::modify_scope(m, f.into_obj())?;
    Ok(())
}

/// `elabOmit`'s term part: the unique names of the section variables the omits match, each omit
/// required to match one.
fn omitted_vars(
    t: &mut lean_types::monad::TermM<'_>,
    omits: &[Syntax],
    vars: &lean_obj::LArray<lean_types::lean::expr::Expr>,
) -> CommandResult<Vec<Name>> {
    use crate::meta::basic::{LocalDeclExt as _, MetaOps as _};
    use lean_obj::Value as _;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let name_eq = |a: &Name, b: &Name| {
        slean_rt::containers::name::quick_cmp(a, b) == std::cmp::Ordering::Equal
    };
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(t, false)?;
    // The messages of re-elaborating the section variables were already logged by `variable`.
    crate::env::core_m_ops::reset_message_log(t.inner_mut().inner_mut())?;
    // Resolve each omit to a variable user name or a type pattern.
    let mut elaborated: Vec<OmitTarget> = Vec::with_capacity(omits.len());
    for o in omits {
        if slean_init::core_data::init::prelude::syntax_is_of_kind(o.clone(), IDENT_KIND.get()) {
            elaborated.push(OmitTarget::Name(
                slean_init::core_data::init::prelude::syntax_get_id(o),
            ));
        } else if slean_init::core_data::init::prelude::syntax_is_of_kind(
            o.clone(),
            INST_BINDER.get(),
        ) {
            let a = arg(o, 1);
            if slean_init::core_data::init::prelude::syntax_matches_null(
                a.clone(),
                &Nat::from_u64(2),
            ) {
                elaborated.push(OmitTarget::Name(
                    slean_init::core_data::init::prelude::syntax_get_id(&arg(&a, 0)),
                ));
            } else if slean_init::core_data::init::prelude::syntax_matches_null(
                a,
                &Nat::from_u64(0),
            ) {
                let ty = lean_obj::Shared::new(arg(o, 2));
                let k = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
                    0,
                    move |t, _| {
                        crate::elab::synthetic_m_vars::elab_term_and_synthesize(
                            t,
                            ty.get().clone(),
                            LOption::none(),
                        )
                        .map(|e| e.into_obj())
                        .map_err(|e| e.into_obj())
                    },
                );
                let e = crate::elab::term::term_elab_m::without_err_to_sorry_imp(t, k.into_obj())?;
                elaborated.push(OmitTarget::Type(lean_types::lean::expr::Expr::from_obj(e)));
            } else {
                return Err(crate::elab::exception::unsupported_syntax_exception());
            }
        } else {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        }
    }
    // Check that each omit is actually used in the end.
    let mut omits_used = vec![false; omits.len()];
    let mut omitted: Vec<Name> = Vec::new();
    let mut rev_section_fvars: std::collections::HashMap<
        u64,
        Vec<(lean_types::lean::expr::FVarId, Name)>,
    > = std::collections::HashMap::new();
    let fvar_key = |id: &lean_types::lean::expr::FVarId| {
        use lean_types::lean::expr::FVarIdApi as _;
        crate::data::data::name::hash_ex(id.name().clone())
    };
    let section_fvars = t.ctx().section_f_vars().clone();
    slean_rt::containers::tree_map::raw::foldl(&section_fvars, (), |(), uid, var| {
        let uid = Name::cast_ref(uid).clone();
        let id =
            crate::data::vocab::expr::fvar_id_bang(lean_types::lean::expr::Expr::cast_ref(var));
        let bucket = rev_section_fvars.entry(fvar_key(&id)).or_default();
        bucket.retain(|(k, _)| !fvar_eq(k, &id));
        bucket.push((id, uid));
    });
    for var in vars.iter() {
        let id = crate::data::vocab::expr::fvar_id_bang(var);
        let ldecl = crate::meta::meta_basic::fvar_id_get_decl(t.inner_mut(), &id)?;
        let mut found = None;
        for (idx, o) in elaborated.iter().enumerate() {
            let hit = match o {
                OmitTarget::Name(n) => {
                    name_eq(&crate::data::vocab::local_context::user_name(&ldecl), n)
                }
                OmitTarget::Type(ty) => {
                    let mctx = t.inner().mctx();
                    let r = crate::meta::basic_misc::exports::is_def_eq(
                        t.inner_mut(),
                        ty.clone(),
                        ldecl.type_().clone(),
                    )?;
                    t.inner_mut().set_mctx(mctx);
                    r
                }
            };
            if hit {
                found = Some(idx);
                break;
            }
        }
        if let Some(idx) = found {
            let uid = rev_section_fvars.get(&fvar_key(&id)).and_then(|b| {
                b.iter()
                    .find(|(k, _)| fvar_eq(k, &id))
                    .map(|(_, u)| u.clone())
            });
            match uid {
                Some(uid) => {
                    omitted.push(uid);
                    omits_used[idx] = true;
                }
                None => {
                    let msg = compose(
                        compose(
                            crate::data::vocab::message_format::string_to_message_data_port(
                                LString::new("invalid 'omit', `"),
                            ),
                            crate::data::vocab::message::message_of_name(
                                crate::data::vocab::local_context::user_name(&ldecl),
                            ),
                        ),
                        crate::data::vocab::message_format::string_to_message_data_port(
                            LString::new("` has not been declared in the current scope"),
                        ),
                    );
                    return crate::elab::port_util::throw_error(t, msg);
                }
            }
        }
    }
    for (o, used) in omits.iter().zip(omits_used.iter()) {
        if !used {
            let msg = compose(
                compose(
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "`",
                    )),
                    crate::data::vocab::message_format::of_syntax(o.clone()),
                ),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "` did not match any variables in the current scope",
                )),
            );
            return crate::elab::port_util::throw_error(t, msg);
        }
    }
    Ok(omitted)
}

/// `a == b` on free variable ids (their names).
fn fvar_eq(a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId) -> bool {
    use lean_types::lean::expr::FVarIdApi as _;
    slean_rt::containers::name::quick_cmp(a.name(), b.name()) == std::cmp::Ordering::Equal
}

// `elabWhere` (BuiltinCommand.lean): `#where` describes the current scope as the commands that
// would recreate it.

use lean_obj::Value as _;
use lean_types::init::data::format::basic::FormatApi as _;
use lean_types::init::prelude::{SourceInfoApi as _, SyntaxApi as _};
use lean_types::lean::exception::ExceptionApi as _;

static NAMESPACE_CMD: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "namespace"]));
static UNIVERSE_CMD: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "universe"]));
static INCLUDE_CMD: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "include"]));
static OPEN_CMD: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "open"]));
static OPEN_SIMPLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "openSimple"]));
static OPEN_HIDING: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "openHiding"]));
static OPEN_RENAMING: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "openRenaming"]));
static OPEN_RENAMING_ITEM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "openRenamingItem"]));
static SET_OPTION_CMD: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "set_option"]));
static NUM_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["num"]));
static ELAB_ASYNC: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "async"]));

/// The quotation helpers of `elabWhere`: nodes and atoms at the command's reference.
struct WhereQuot {
    info: lean_types::init::prelude::SourceInfo,
}

impl WhereQuot {
    fn new(m: &mut CommandM<'_>) -> CommandResult<Self> {
        let r = crate::elab::command::get_ref(m)?;
        Ok(WhereQuot {
            info: slean_init::core_data::init::prelude::source_info_from_ref(&r, false),
        })
    }
    fn atom(&self, s: &str) -> Syntax {
        Syntax::atom(self.info.clone(), LString::new(s))
    }
    fn node(&self, k: &Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(
            self.info.clone(),
            k.clone(),
            lean_obj::LArray::from_vec(args),
        )
    }
    fn null(&self, args: Vec<Syntax>) -> Syntax {
        self.node(NULL.get(), args)
    }
}

/// `mkIdent n`.
fn mk_ident_raw(n: Name) -> Syntax {
    use lean_types::init::prelude::TSyntaxApi as _;
    slean_init::core_data::init::meta::defs::mk_ident(n)
        .raw()
        .clone()
}

/// A coerced string's message (`ofFormat (text s)`).
fn fmt_msg(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(LString::new(s)),
    )
}

/// `ofFormat (text s)` of an owned string.
fn fmt_msg_owned(s: LString) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message::message_of_format(
        lean_types::init::data::format::basic::Format::text(s),
    )
}

/// `elabWhere`: logs the commands that recreate the current scope (its section header, namespace,
/// open declarations, universes, variables, included and omitted variables and set options).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.where",
    decl = "Lean.Elab.Command.elabWhere",
    lean_src = "Lean/Elab/BuiltinCommand.lean:632"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabWhere", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn elab_where(m: &mut CommandM<'_>, _stx: &Syntax) -> CommandResult<()> {
    use lean_types::init::prelude::TSyntaxApi as _;
    let scope = get_scope(m)?;
    let mut msg: Vec<lean_types::lean::message::MessageData> = Vec::new();
    let is_expose = scope.attrs().iter().any(|a| {
        let a = a.raw();
        let is = |s: &Syntax, k: &Name| {
            slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), k)
        };
        let null0 = |s: &Syntax| {
            slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::from_u64(0))
        };
        is(a, ATTR_INSTANCE.get())
            && is(&arg(a, 0), ATTR_KIND.get())
            && null0(&arg(&arg(a, 0), 0))
            && is(&arg(a, 1), ATTR_SIMPLE.get())
            && slean_init::core_data::init::prelude::syntax_matches_ident(
                &arg(&arg(a, 1), 0),
                EXPOSE.get(),
            )
            && null0(&arg(&arg(a, 1), 1))
    });
    // Section header
    if is_expose || scope.is_public() || scope.is_noncomputable() || scope.is_meta() {
        let q = WhereQuot::new(m)?;
        // The tokens are `Syntax.missing`, so their atoms have no source information.
        let tk_atom = |s: &str| {
            Syntax::atom(
                slean_init::core_data::init::prelude::source_info_from_ref(
                    &Syntax::missing(),
                    true,
                ),
                LString::new(s),
            )
        };
        let opt = |on: bool, parts: Vec<Syntax>| q.null(if on { parts } else { vec![] });
        let header = q.node(
            SECTION_HEADER.get(),
            vec![
                opt(
                    is_expose,
                    vec![q.atom("@["), tk_atom("expose"), q.atom("]")],
                ),
                opt(scope.is_public(), vec![tk_atom("public")]),
                opt(scope.is_noncomputable(), vec![tk_atom("noncomputable")]),
                opt(scope.is_meta(), vec![tk_atom("meta")]),
            ],
        );
        let section = q.node(
            SECTION.get(),
            vec![header, q.atom("section"), q.null(vec![])],
        );
        msg.push(crate::data::vocab::message_format::of_syntax(section));
    }
    // Namespace
    if !matches!(scope.curr_namespace().view(), NameView::Anonymous) {
        let q = WhereQuot::new(m)?;
        let ns = q.node(
            NAMESPACE_CMD.get(),
            vec![
                q.atom("namespace"),
                mk_ident_raw(scope.curr_namespace().clone()),
            ],
        );
        msg.push(crate::data::vocab::message_format::of_syntax(ns));
    }
    // Open namespaces
    let open_decls: Vec<lean_types::lean::data::open_decl::OpenDecl> =
        scope.open_decls().iter().cloned().collect();
    if let Some(open_msg) = describe_open_decls(m, open_decls.into_iter().rev().collect())? {
        msg.push(open_msg);
    }
    // Universe levels
    if scope.level_names().iter().next().is_some() {
        let q = WhereQuot::new(m)?;
        let levels: Vec<Syntax> = scope
            .level_names()
            .iter()
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .map(|n| mk_ident_raw(n.clone()))
            .collect();
        let u = q.node(UNIVERSE_CMD.get(), vec![q.atom("universe"), q.null(levels)]);
        msg.push(crate::data::vocab::message_format::of_syntax(u));
    }
    // Variables
    if !scope.var_decls().is_empty() {
        let q = WhereQuot::new(m)?;
        let decls: Vec<Syntax> = scope
            .var_decls()
            .iter()
            .map(|d| {
                slean_init::core_data::init::meta::defs::syntax_unset_trailing(d.raw().clone())
            })
            .collect();
        let v = q.node(
            VARIABLE.get(),
            vec![q.null(vec![]), q.atom("variable"), q.null(decls)],
        );
        msg.push(crate::data::vocab::message_format::of_syntax(v));
    }
    let idents = |names: &lean_types::List<Name>| -> Vec<Syntax> {
        names
            .iter()
            .map(|n| mk_ident_raw(slean_init::core_data::init::prelude::name_erase_macro_scopes(n)))
            .collect()
    };
    // Included variables
    if scope.included_vars().iter().next().is_some() {
        let q = WhereQuot::new(m)?;
        let ids = idents(scope.included_vars());
        let c = q.node(INCLUDE_CMD.get(), vec![q.atom("include"), q.null(ids)]);
        msg.push(crate::data::vocab::message_format::of_syntax(c));
    }
    // Omitted variables
    if scope.omitted_vars().iter().next().is_some() {
        let q = WhereQuot::new(m)?;
        let ids = idents(scope.omitted_vars());
        let c = q.node(OMIT.get(), vec![q.atom("omit"), q.null(ids)]);
        msg.push(crate::data::vocab::message_format::of_syntax(c));
    }
    // Options
    if let Some(options_msg) = describe_options(m, scope.opts())? {
        msg.push(options_msg);
    }
    let out = if msg.is_empty() {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "-- In root namespace with initial scope",
        ))
    } else {
        crate::data::vocab::message::message_join_sep(
            lean_types::List::from_vec(msg),
            fmt_msg("\n\n"),
        )
    };
    crate::elab::log::log_info(m, out)?;
    Ok(())
}

/// `elabWhere.describeOpenDecls ds`: `open` commands for the open declarations (simple ones
/// grouped, `hiding` and `renaming` ones alone).
fn describe_open_decls(
    m: &mut CommandM<'_>,
    ds: Vec<lean_types::lean::data::open_decl::OpenDecl>,
) -> CommandResult<Option<lean_types::lean::message::MessageData>> {
    use lean_types::lean::data::open_decl::OpenDeclView;
    let mut lines: Vec<lean_types::lean::message::MessageData> = Vec::new();
    let mut simple: Vec<Name> = Vec::new();
    let flush = |m: &mut CommandM<'_>,
                 lines: &mut Vec<lean_types::lean::message::MessageData>,
                 simple: &mut Vec<Name>|
     -> CommandResult<()> {
        if simple.is_empty() {
            return Ok(());
        }
        let q = WhereQuot::new(m)?;
        let ids: Vec<Syntax> = simple.iter().map(|n| mk_ident_raw(n.clone())).collect();
        let c = q.node(
            OPEN_CMD.get(),
            vec![q.atom("open"), q.node(OPEN_SIMPLE.get(), vec![q.null(ids)])],
        );
        lines.push(crate::data::vocab::message_format::of_syntax(c));
        simple.clear();
        Ok(())
    };
    for d in ds {
        match d.view() {
            OpenDeclView::Explicit { id, decl_name } => {
                flush(m, &mut lines, &mut simple)?;
                let ns = crate::data::data::name::get_prefix(decl_name);
                let from = Name::str(
                    Name::anonymous(),
                    crate::data::data::name::get_string_bang(decl_name),
                );
                let q = WhereQuot::new(m)?;
                let item = q.node(
                    OPEN_RENAMING_ITEM.get(),
                    vec![mk_ident_raw(from), q.atom("→"), mk_ident_raw(id.clone())],
                );
                let c = q.node(
                    OPEN_CMD.get(),
                    vec![
                        q.atom("open"),
                        q.node(
                            OPEN_RENAMING.get(),
                            vec![mk_ident_raw(ns), q.atom("renaming"), q.null(vec![item])],
                        ),
                    ],
                );
                lines.push(crate::data::vocab::message_format::of_syntax(c));
            }
            OpenDeclView::Simple { ns, except } => {
                if except.iter().next().is_none() {
                    simple.push(ns.clone());
                } else {
                    flush(m, &mut lines, &mut simple)?;
                    let q = WhereQuot::new(m)?;
                    let ex: Vec<Syntax> = except.iter().map(|n| mk_ident_raw(n.clone())).collect();
                    let c = q.node(
                        OPEN_CMD.get(),
                        vec![
                            q.atom("open"),
                            q.node(
                                OPEN_HIDING.get(),
                                vec![mk_ident_raw(ns.clone()), q.atom("hiding"), q.null(ex)],
                            ),
                        ],
                    );
                    lines.push(crate::data::vocab::message_format::of_syntax(c));
                }
            }
            OpenDeclView::_Phantom(..) => unreachable!(),
        }
    }
    flush(m, &mut lines, &mut simple)?;
    Ok(if lines.is_empty() {
        None
    } else {
        Some(crate::data::vocab::message::message_join_sep(
            lean_types::List::from_vec(lines),
            fmt_msg("\n"),
        ))
    })
}

/// `elabWhere.describeOptions opts`: `set_option` commands for the options set to other than their
/// default (unknown ones commented), `Elab.async` left out.
fn describe_options(
    m: &mut CommandM<'_>,
    opts: &lean_types::lean::data::options::Options,
) -> CommandResult<Option<lean_types::lean::message::MessageData>> {
    use lean_types::lean::data::kv_map::{DataValue, DataValueView};
    use lean_types::lean::data::options::{OptionDecl, OptionDeclApi as _, OptionsApi as _};
    // `liftIO`: an IO error becomes an error at the reference.
    let env = m.with_state(|s| s.env().clone());
    let decls = match crate::data::data::options::option_decls(Some(&env)) {
        Ok(d) => d,
        Err(e) => {
            let r = crate::elab::command::get_ref(m)?;
            let msg = fmt_msg_owned(slean_init::system::init::system::io_error::to_string(e));
            return Err(Exception::error(r, msg));
        }
    };
    let mut entries: Vec<(Name, DataValue)> = Vec::new();
    slean_rt::containers::tree_map::raw::foldl(opts.map(), (), |(), k, v| {
        entries.push((Name::cast_ref(k).clone(), DataValue::cast_ref(v).clone()));
    });
    let mut lines: Vec<lean_types::lean::message::MessageData> = Vec::new();
    for (name, val) in entries {
        // `#guard_msgs` sets this option internally; it does not belong in its output.
        if slean_rt::containers::name::quick_cmp(&name, ELAB_ASYNC.get())
            == std::cmp::Ordering::Equal
        {
            continue;
        }
        let decl = slean_rt::containers::tree_map::raw::get_entry(
            &|a: &Obj, b: &Obj| {
                slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
            },
            &decls,
            name.as_obj(),
        )
        .map(|(_, d)| OptionDecl::cast_ref(d).clone());
        let (is_set, is_unknown) = match &decl {
            Some(d) => (
                !::lean_types::lean::data::kv_map::lean_inst_beq_data_value_beq::<
                    crate::data::derive_rt::Rt,
                >(d.def_value(), &val),
                false,
            ),
            None => (true, true),
        };
        if !is_set {
            continue;
        }
        let q = WhereQuot::new(m)?;
        let value = match val.view() {
            DataValueView::OfBool { v: true } => q.atom("true"),
            DataValueView::OfBool { v: false } => q.atom("false"),
            DataValueView::OfString { v } => {
                use lean_types::init::prelude::TSyntaxApi as _;
                slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
                    v.clone(),
                    lean_types::init::prelude::SourceInfo::none(),
                )
                .raw()
                .clone()
            }
            DataValueView::OfNat { v } => {
                use lean_types::init::prelude::TSyntaxApi as _;
                slean_init::core_data::init::meta::defs::syntax_mk_nat_lit(
                    v.clone(),
                    lean_types::init::prelude::SourceInfo::none(),
                )
                .raw()
                .clone()
            }
            _ => q.node(NUM_KIND.get(), vec![q.atom("0")]),
        };
        let cmd = q.node(
            SET_OPTION_CMD.get(),
            vec![
                q.atom("set_option"),
                mk_ident_raw(name.clone()),
                q.null(vec![]),
                value,
            ],
        );
        if is_unknown {
            lines.push(compose(
                compose(
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "-- ",
                    )),
                    crate::data::vocab::message_format::of_syntax(cmd),
                ),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    " -- unknown option",
                )),
            ));
        } else {
            lines.push(crate::data::vocab::message_format::of_syntax(cmd));
        }
    }
    Ok(if lines.is_empty() {
        None
    } else {
        Some(crate::data::vocab::message::message_join_sep(
            lean_types::List::from_vec(lines),
            fmt_msg("\n"),
        ))
    })
}

// `elabReduce` (BuiltinCommand.lean): `#reduce`.

static REDUCE_CMD: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "reduceCmd"]));
static SMART_UNFOLDING: LeanLazy<Name> = LeanLazy::new(|| name_of(&["smartUnfolding"]));

/// `elabReduce stx`: `#reduce%$tk $cfg $term` — the term elaborated, checked (with `check`) and
/// reduced with the configuration's transparency and `smartUnfolding`, then logged at `#reduce`.
#[lean_obj::builtin_command_elab(
    "Lean.reduceCmd",
    decl = "Lean.Elab.Command.elabReduce",
    lean_src = "Lean/Elab/BuiltinCommand.lean:265",
    range = "265:39-280:22",
    selection = "265:43-265:53"
)]
#[lean_obj::lean_export("Lean.Elab.Command.elabReduce", boxed)]
pub fn elab_reduce(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    use lean_types::init::meta_types::{ReduceConfig, ReduceConfigApi as _, TransparencyMode};
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), REDUCE_CMD.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let tk = arg(&stx, 0);
    let cfg_stx = arg(&stx, 1);
    let term = arg(&stx, 2);
    let init = ReduceConfig::mk(
        false,
        false,
        false,
        TransparencyMode::All,
        false,
        true,
        false,
    );
    let cfg = elab_reduce_config(m, cfg_stx, init, true)?;
    elab_reduce_go(m, tk, term, cfg)
}

/// `elabReduce.go tk term cfg`.
fn elab_reduce_go(
    m: &mut CommandM<'_>,
    tk: Syntax,
    term: Syntax,
    cfg: lean_types::init::meta_types::ReduceConfig,
) -> CommandResult<()> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::Value as _;
    use lean_types::init::meta_types::ReduceConfigApi as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let (tk, term, cfg) = (
        lean_obj::Shared::new(tk),
        lean_obj::Shared::new(term),
        lean_obj::Shared::new(cfg),
    );
    let body = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |t, _| {
            let (tk, term, cfg) = (tk.get(), term.get(), cfg.get());
            (|| -> CommandResult<()> {
                let e = crate::elab::term::term_elab_m::elab_term(
                    t,
                    term.clone(),
                    LOption::none(),
                    true,
                    true,
                )?;
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(
                    t,
                    cfg.ignore_stuck_tc(),
                )?;
                let e = crate::elab::term::term_elab_m::instantiate_mvars_spec(t, e)?;
                if cfg.check() {
                    // Users might be testing out buggy elaborators: typecheck before proceeding.
                    let tk = tk.clone();
                    let e = e.clone();
                    crate::elab::port_util::with_core_ctx_t(
                        t,
                        move |ctx| {
                            let r =
                                slean_init::core_data::init::prelude::replace_ref(&tk, ctx.r#ref());
                            ctx.with_ref(r)
                        },
                        move |t| {
                            crate::meta::check::exports::check(
                                t.inner_mut(),
                                e,
                                lean_types::init::meta_types::TransparencyMode::from_repr(0),
                            )
                            .map(drop)
                        },
                    )?;
                }
                let e = crate::elab::term::term_elab_m::instantiate_mvars_spec(t, e)?;
                let never = crate::elab::port_util::closure_fn(1, |_args| Obj::boxed(0));
                let e =
                    crate::elab::term::term_elab_m::level_mvar_to_param(t, e, never.into_obj())?;
                let smart = cfg.smart_unfolding();
                let tk = tk.clone();
                let cfg = cfg.clone();
                crate::elab::port_util::with_core_ctx_t(
                    t,
                    move |ctx| {
                        let opts = crate::data::data::options::set_bool(
                            ctx.to_cold().options().clone(),
                            SMART_UNFOLDING.get().clone(),
                            smart,
                        );
                        crate::env::core_m_ops::context_set_options(ctx, opts)
                    },
                    move |t| -> CommandResult<()> {
                        let e = t.inner_mut().with_transparency(cfg.transparency(), |m| {
                            crate::meta::reduce::exports::reduce(
                                m,
                                e,
                                !cfg.implicits(),
                                !cfg.types(),
                                !cfg.proofs(),
                            )
                        })?;
                        crate::elab::log::log_info_at(
                            t,
                            &tk,
                            crate::data::vocab::message_format::of_expr_port(e),
                        )?;
                        Ok(())
                    },
                )
            })()
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
        },
    );
    let body = lean_obj::Shared::new(body.into_obj());
    let elab_fn = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |t, _args| {
            crate::elab::term::term_elab_m::with_decl_name(
                t,
                name_of(&["_reduce"]),
                body.get().clone(),
            )
            .map_err(|e| e.into_obj())
        },
    );
    let elab_fn = lean_obj::Shared::new(elab_fn.into_obj());
    let run = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _args| {
            crate::elab::command::run_term_elab_m(m, elab_fn.get().clone())
                .map_err(|e| e.into_obj())
        },
    );
    let env = m.with_state(|s| s.env().clone());
    crate::elab::log::with_env(
        m,
        crate::env::environment::unlock_async(env),
        run.into_obj(),
    )?;
    Ok(())
}

use lean_types::init::meta_types::ReduceConfig;

/// `elabReduceConfig cfg init logExceptions` (`declare_command_config_elab elabReduceConfig
/// Command.ReduceConfig`, src/Lean/Elab/ConfigEval/Builtins.lean): `#reduce`'s configuration
/// elaborated by the shared configuration engine under `Command.liftTermElabM`.
pub fn elab_reduce_config(
    m: &mut CommandM<'_>,
    cfg: Syntax,
    init: ReduceConfig,
    log_exceptions: bool,
) -> CommandResult<ReduceConfig> {
    let cfg = lean_obj::Shared::new(cfg);
    let init = lean_obj::Shared::new(init);
    let x = crate::elab::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |t, _args| {
            let c = t.inner_mut().inner_mut();
            crate::elab::config_eval::engine::elab_config(
                c,
                &<ReduceConfig as lean_types::derive_config::LeanConfigTy>::TY,
                &crate::elab::config_eval::engine::View::default(),
                cfg.get().clone(),
                init.get().clone().into_obj(),
                log_exceptions,
            )
            .map_err(|e| e.into_obj())
        },
    );
    crate::elab::command::lift_term_elab_m(m, x.into_obj()).map(ReduceConfig::from_obj)
}

/// `elabReduceConfig`.
#[lean_obj::lean_export("Lean.Elab.Command.elabReduceConfig", boxed)]
pub fn entry_elab_reduce_config(
    m: &mut CommandM<'_>,
    cfg: Syntax,
    init: ReduceConfig,
    log_exceptions: bool,
) -> CommandResult<ReduceConfig> {
    elab_reduce_config(m, cfg, init, log_exceptions)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_private_lean_elab_builtincommand_0_lean_elab_command_instevalexprreduceconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_BuiltinCommand_0__Lean_Elab_Command_instEvalExprReduceConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.instEvalExprReduceConfig", module = "Lean.Elab.BuiltinCommand")] pub c_l_private_lean_elab_builtincommand_0_lean_elab_command_instevalexprreduceconfig "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.instEvalExprReduceConfig" = {
        let v1925_x_1 = boxed(0);
        let v1930_x_1 = s("ReduceConfig");
        let v1930_x_2 = s("Command");
        let v1930_x_3 = s("Meta");
        let v1930_x_4 = s("Lean");
        let v1925_x_2 = f_l_lean_name_mkstr4(v1930_x_4.clone(), v1930_x_3.clone(), v1930_x_2.clone(), v1930_x_1.clone());
        let v1926_x_1 = f_l_lean_expr_const_override(v1925_x_2.clone(), v1925_x_1.clone());
        let v1927_x_1 = ctor(1, [v1926_x_1.clone()], 0).finish();
        let v1927_x_2 = obj(p_l_private_lean_elab_builtincommand_0_lean_elab_command_instevalexprreduceconfig_evalexpr_boxed_0());
        ctor(0, [v1927_x_2.clone(), v1927_x_1.clone()], 0).finish()
    } }
}

/// The `evalConfigItem` constants (`def_eval_config_item`, private) of this file's `declare_config_elab`s: the `EvalConfigItem` their bodies use, as compiled code reads it (spec 035 FR10).
pub mod eval_config_items {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.elabReduceConfig.evalConfigItem", module = "Lean.Elab.BuiltinCommand")] pub c_l_reduce_evalconfigitem "_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.elabReduceConfig.evalConfigItem" = {
        crate::elab::config_eval::engine::eval_config_item(&<lean_types::init::meta_types::ReduceConfig as lean_types::derive_config::LeanConfigTy>::TY, &crate::elab::config_eval::engine::View::default())
    } }
}
