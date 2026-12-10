//! Port of Lean v4.36.0's `src/Lean/Elab/Declaration.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the syntax queries on declaration commands and `findCommonPrefix`. The command
//! elaborators and the quotation-built macros stay compiled for now.

use crate::options::name_of;
use lean_calls::init::prelude::get_arg;
use lean_obj::{HashEq, LArray, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod};

fn arg(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

fn kind(stx: &Syntax) -> Name {
    lean_calls::init::prelude::get_kind(stx.clone())
}

fn cmd(s: &str) -> Name {
    name_of(&["Lean", "Parser", "Command", s])
}

static DECLARATION: LeanLazy<Name> = LeanLazy::new(|| cmd("declaration"));
static NAMED_DECL_KINDS: LeanLazy<LArray<Name>> = LeanLazy::new(|| {
    LArray::from_vec(
        [
            "abbrev",
            "definition",
            "theorem",
            "opaque",
            "axiom",
            "inductive",
            "classInductive",
            "structure",
        ]
        .iter()
        .map(|s| cmd(s))
        .collect(),
    )
});
static INSTANCE: LeanLazy<Name> = LeanLazy::new(|| cmd("instance"));
static PREAMBLE_KINDS: LeanLazy<LArray<Name>> = LeanLazy::new(|| {
    LArray::from_vec(
        ["variable", "universe", "check", "set_option", "open"]
            .iter()
            .map(|s| cmd(s))
            .collect(),
    )
});

/// `isNamedDecl stx`: a declaration that always has a name.
pub fn is_named_decl(stx: Syntax) -> bool {
    is_named_decl_ref(&stx)
}

fn is_named_decl_ref(stx: &Syntax) -> bool {
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), DECLARATION.get()) {
        return false;
    }
    let k = kind(&arg(stx, 1));
    NAMED_DECL_KINDS.get().iter().any(|n| name_beq(&k, n))
}

/// `isInstanceDecl stx`: an `instance` declaration.
pub fn is_instance_decl(stx: Syntax) -> bool {
    is_instance_decl_ref(&stx)
}

fn is_instance_decl_ref(stx: &Syntax) -> bool {
    lean_calls::init::prelude::is_of_kind(stx.clone(), DECLARATION.get())
        && name_beq(&kind(&arg(stx, 1)), INSTANCE.get())
}

/// `getDeclName? stx`: the declared name, if the declaration has one.
pub fn get_decl_name_q(stx: Syntax) -> LOption<Name> {
    let stx = &stx;
    if is_named_decl_ref(stx) {
        let r = crate::decl_modifiers::expand_decl_id_core(&arg(&arg(stx, 1), 1));
        LOption::some(r.fst().clone())
    } else if is_instance_decl_ref(stx) {
        let opt_decl_id = arg(&arg(stx, 1), 3);
        if lean_calls::init::meta::defs::is_none(&opt_decl_id) {
            LOption::none()
        } else {
            let r = crate::decl_modifiers::expand_decl_id_core(&arg(&opt_decl_id, 0));
            LOption::some(r.fst().clone())
        }
    } else {
        LOption::none()
    }
}

/// `isMutualDefLike stx`: every element of the `mutual` block is definition-like.
pub fn is_mutual_def_like(stx: &Syntax) -> bool {
    lean_calls::init::prelude::get_args(&arg(stx, 1))
        .iter()
        .all(|elem| crate::def_view::is_def_like(arg(elem, 1)))
}

/// `isMutualPreambleCommand stx`: a command allowed before the declarations of a `mutual` block.
pub fn is_mutual_preamble_command(stx: Syntax) -> bool {
    let k = kind(&stx);
    PREAMBLE_KINDS.get().iter().any(|n| name_beq(&k, n))
}

/// `splitMutualPreamble elems`: the preamble commands and the rest, when there are both.
pub fn split_mutual_preamble(
    elems: LArray<Syntax>,
) -> LOption<Prod<LArray<Syntax>, LArray<Syntax>>> {
    split_mutual_preamble_loop(elems, Nat::from_u64(0))
}

/// `splitMutualPreamble.loop elems i`: the split at the first non-preamble command from `i`.
pub fn split_mutual_preamble_loop(
    elems: LArray<Syntax>,
    i: Nat,
) -> LOption<Prod<LArray<Syntax>, LArray<Syntax>>> {
    let v: Vec<Syntax> = elems.iter().cloned().collect();
    // An index past `usize` is past the array's end.
    let Some(mut i) = i.to_u64().and_then(|i| usize::try_from(i).ok()) else {
        return LOption::none();
    };
    while i < v.len() {
        if is_mutual_preamble_command(v[i].clone()) {
            i += 1;
        } else if i == 0 {
            return LOption::none();
        } else {
            return LOption::some(Prod::new(
                LArray::from_vec(v[..i].to_vec()),
                LArray::from_vec(v[i..].to_vec()),
            ));
        }
    }
    LOption::none()
}

/// `findCommonPrefix.findCommon as bs`: the common leading components, appended.
pub fn find_common_prefix_find_common(r#as: List<Name>, bs: &List<Name>) -> Name {
    let a: Vec<Name> = r#as.iter().cloned().collect();
    let b: Vec<Name> = bs.iter().cloned().collect();
    find_common(&a, &b)
}

fn find_common(a: &[Name], b: &[Name]) -> Name {
    match (a.split_first(), b.split_first()) {
        (Some((x, xs)), Some((y, ys))) if name_beq(x, y) => {
            lean_calls::init::prelude::name_append(x.clone(), find_common(xs, ys))
        }
        _ => Name::anonymous(),
    }
}

fn components(n: &Name) -> Vec<Name> {
    lean_calls::lean::data::name::components(n.clone())
        .iter()
        .cloned()
        .collect()
}

fn is_anonymous(n: &Name) -> bool {
    n.as_obj().unbox().is_some()
}

/// `findCommonPrefix.go n ns`: the common prefix of `n` and every name of `ns`.
pub fn find_common_prefix_go(n: Name, ns: List<Name>) -> Name {
    let mut n = n;
    for n2 in ns.iter() {
        if is_anonymous(&n) {
            return Name::anonymous();
        }
        n = find_common(&components(&n), &components(n2));
    }
    n
}

/// `findCommonPrefix ns`: the common namespace of the names.
pub fn find_common_prefix(ns: List<Name>) -> Name {
    let v: Vec<Name> = ns.iter().cloned().collect();
    match v.split_first() {
        None => Name::anonymous(),
        Some((first, rest)) => find_common_prefix_go(first.clone(), List::from_vec(rest.to_vec())),
    }
}

/// The `assert!` failure of `setDeclIdName`/`setDeclName`: Lean's panic message (printed) and the
/// default syntax as the result.
fn assertion_panic(decl: &str, line: u64, col: u64, msg: &str) -> Syntax {
    let msg = lean_calls::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new("Lean.Elab.Declaration"),
        &lean_obj::LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &lean_obj::LString::new(msg),
    );
    lean_calls::lean::elab::declaration::panic_at_set_decl_id_name(msg)
}

/// `setDeclIdName declId nameNew`: the declaration identifier with its name replaced (keeping the
/// head position and any universe parameters).
pub fn set_decl_id_name(decl_id: Syntax, name_new: Name) -> Syntax {
    use lean_types::ProdApi;
    let id = crate::decl_modifiers::expand_decl_id_core(&decl_id)
        .fst()
        .clone();
    if lean_calls::lean::data::name::is_prefix_of(&name_of(&["_root_"]), &id) {
        return assertion_panic(
            "_private.Lean.Elab.Declaration.0.Lean.Elab.Command.setDeclIdName",
            30,
            2,
            "assertion violation: !(`_root_).isPrefixOf id\n  ",
        );
    }
    let ident = Syntax::from_obj(lean_calls::init::meta::defs::lean_mk_ident(name_new).into_obj());
    let id_stx = lean_calls::init::meta::defs::set_info(
        lean_calls::init::prelude::get_head_info(&decl_id),
        ident,
    );
    if lean_calls::init::prelude::is_ident(&decl_id) {
        id_stx
    } else {
        lean_calls::init::syntax::set_arg(decl_id, &Nat::from_u64(0), id_stx)
    }
}

/// `setDeclName stx name`: the declaration with its name replaced (nameless instances unchanged).
pub fn set_decl_name(stx: Syntax, name: Name) -> Syntax {
    use lean_calls::init::syntax::set_arg;
    let n = |i: u64| Nat::from_u64(i);
    if is_named_decl(stx.clone()) {
        let s1 = get_arg(&stx, &n(1));
        let id = set_decl_id_name(get_arg(&s1, &n(1)), name);
        set_arg(stx, &n(1), set_arg(s1, &n(1), id))
    } else if is_instance_decl(stx.clone()) {
        let s1 = get_arg(&stx, &n(1));
        let s13 = get_arg(&s1, &n(3));
        if lean_calls::init::meta::defs::is_none(&s13) {
            return assertion_panic(
                "_private.Lean.Elab.Declaration.0.Lean.Elab.Command.setDeclName",
                81,
                4,
                "assertion violation: !stx[1][3].isNone\n    ",
            );
        }
        let id = set_decl_id_name(get_arg(&s13, &n(0)), name);
        set_arg(stx, &n(1), set_arg(s1, &n(3), set_arg(s13, &n(0), id)))
    } else {
        stx
    }
}

/// `elabAxiom modifiers stx`: `axiom c : type`: the axiom added (with its attributes, doc string
/// and info).
pub fn elab_axiom(
    m: &mut lean_types::monad::CommandM<'_>,
    modifiers: lean_types::lean::elab::decl_modifiers::Modifiers,
    stx: Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_types::ProdApi;
    let decl_id = get_arg(&stx, &Nat::from_u64(1));
    let sig = crate::decl_util::expand_decl_sig(&get_arg(&stx, &Nat::from_u64(2)));
    let (binders, type_stx) = (sig.fst().clone(), sig.snd().clone());
    let elab_fn = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        1,
        move |m, args| {
            let vars = LArray::<lean_types::lean::expr::Expr>::from_obj(args[0].clone());
            let ax = AxiomElab {
                modifiers: modifiers.clone(),
                stx: stx.clone(),
                decl_id: decl_id.clone(),
                binders: binders.clone(),
                type_stx: type_stx.clone(),
                vars,
            };
            elab_axiom_body(m, std::rc::Rc::new(ax))
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    lean_calls::lean::elab::command::run_term_elab_m::<lean_obj::Obj>(m, elab_fn.into_obj())?;
    Ok(())
}

/// What `elabAxiom`'s nested continuations share.
struct AxiomElab {
    modifiers: lean_types::lean::elab::decl_modifiers::Modifiers,
    stx: Syntax,
    decl_id: Syntax,
    binders: Syntax,
    type_stx: Syntax,
    vars: LArray<lean_types::lean::expr::Expr>,
}

/// The `runTermElabM` body of `elabAxiom`.
fn elab_axiom_body(
    m: &mut lean_types::monad::TermM<'_>,
    ax: std::rc::Rc<AxiomElab>,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::closure::Closure;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::elab::attributes::AttributeApi as _;
    use lean_types::lean::elab::decl_modifiers::{ExpandDeclIdResultApi, ModifiersApi as _};
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::monad::TermFamily;
    let scope_level_names = crate::term::term_elab_m::get_level_names(m)?;
    let curr_ns = m.inner().inner().ctx().to_cold().curr_namespace().clone();
    let r = lean_calls::lean::elab::decl_modifiers::expand_decl_id(
        m,
        curr_ns,
        scope_level_names.clone(),
        &ax.decl_id,
        &ax.modifiers,
    )?;
    let short_name = r.short_name().clone();
    let decl_name = r.decl_name().clone();
    let all_user_level_names = r.level_names().clone();
    let doc_q = r.doc_string_q().clone();
    lean_calls::lean::elab::declaration::add_declaration_ranges_for_builtin_at_elab_axiom(
        m,
        decl_name.clone(),
        Syntax::from_obj(ax.modifiers.stx().clone().into_obj()),
        ax.stx.clone(),
    )?;
    let deprecated = ax.modifiers.attrs().iter().any(|a| {
        lean_containers::name::quick_cmp(a.name(), &name_of(&["deprecated"]))
            == std::cmp::Ordering::Equal
    });
    // `elabBinders binders.getArgs fun xs => ...`
    let (ax2, dn, sl, ul, dq) = (
        ax.clone(),
        decl_name.clone(),
        scope_level_names.clone(),
        all_user_level_names.clone(),
        doc_q.clone(),
    );
    let main = Closure::from_monadic_fn::<TermFamily>(1, move |m, args| {
        let xs = LArray::<lean_types::lean::expr::Expr>::from_obj(args[0].clone());
        elab_axiom_main(m, &ax2, &sl, &ul, &dn, &dq, xs)
            .map(|()| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj())
    });
    let binder_args = lean_calls::init::prelude::get_args(&ax.binders);
    let with_binders = Closure::from_monadic_fn::<TermFamily>(0, move |m, _args| {
        lean_calls::lean::elab::binders::elab_binders::<lean_obj::Obj>(
            m,
            binder_args.clone(),
            main.clone().into_obj(),
        )
        .map_err(|e| e.into_obj())
    });
    let ul2 = all_user_level_names.clone();
    let with_levels = Closure::from_monadic_fn::<TermFamily>(0, move |m, _args| {
        lean_calls::lean::elab::term::term_elab_m::with_level_names::<lean_obj::Obj>(
            m,
            ul2.clone(),
            with_binders.clone().into_obj(),
        )
        .map_err(|e| e.into_obj())
    });
    // `withDeprecationContextFromAttrs modifiers.attrs <| withDeclName declName <| ...`
    let dn2 = decl_name.clone();
    let with_decl = Closure::from_monadic_fn::<TermFamily>(0, move |m, _args| {
        if deprecated {
            let ctx = m.ctx().clone().with_check_deprecated(false);
            m.with_ctx(&ctx, |m| {
                crate::term::term_elab_m::with_decl_name(
                    m,
                    dn2.clone(),
                    with_levels.clone().into_obj(),
                )
            })
        } else {
            crate::term::term_elab_m::with_decl_name(m, dn2.clone(), with_levels.clone().into_obj())
        }
        .map_err(|e| e.into_obj())
    });
    let pred = Closure::from_fn(1, move |args| {
        let n = Name::from_obj(args[0].clone());
        lean_obj::Obj::boxed(
            (lean_containers::name::quick_cmp(&short_name, &n) == std::cmp::Ordering::Equal)
                as usize,
        )
    });
    let forbidden = Closure::from_monadic_fn::<TermFamily>(0, move |m, _args| {
        lean_calls::lean::elab::term::term_elab_m::with_auto_bound_implicit_forbidden_pred::<
            lean_obj::Obj,
        >(m, pred.clone().into_obj(), with_decl.clone().into_obj())
        .map_err(|e| e.into_obj())
    });
    crate::term::term_elab_m::with_auto_bound_implicit(m, forbidden.into_obj())?;
    Ok(())
}

/// The body of `elabAxiom` under the binders `xs`.
fn elab_axiom_main(
    m: &mut lean_types::monad::TermM<'_>,
    ax: &AxiomElab,
    scope_level_names: &List<Name>,
    all_user_level_names: &List<Name>,
    decl_name: &Name,
    doc_q: &LOption<lean_types::init::prelude::TSyntax>,
    xs: LArray<lean_types::lean::expr::Expr>,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_types::lean::declaration::{
        AxiomVal, AxiomValApi, ConstantVal, ConstantValApi, Declaration, DeclarationApi,
    };
    use lean_types::lean::elab::decl_modifiers::ModifiersApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    use lean_types::lean::util::collect_level_params::StateApi as _;
    use slean_core::rt::core_m::CoreOps as _;
    let attrs = ax.modifiers.attrs().clone();
    // `AttributeApplicationTime`: afterTypeChecking = 0, afterCompilation = 1, beforeElaboration = 2.
    lean_calls::lean::elab::term::term_elab_m::apply_attributes_at(
        m,
        decl_name.clone(),
        attrs.clone(),
        2,
    )?;
    let ty = crate::term::term_elab_m::elab_type(m, ax.type_stx.clone())?;
    crate::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
    let tail = lean_calls::init::prelude::syntax_get_tail_pos_q(&ax.decl_id, true);
    let xs = crate::term::term_elab_m::add_auto_bound_implicits(m, &xs, tail)?;
    let ty = lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, ty)?;
    let ty = lean_calls::lean::meta::basic::mk_forall_f_vars(
        m.inner_mut(),
        &xs,
        ty,
        false,
        true,
        true,
        1,
    )?;
    let ty = lean_calls::lean::meta::basic::mk_forall_f_vars(
        m.inner_mut(),
        &ax.vars,
        ty,
        true,
        true,
        true,
        1,
    )?;
    let never = lean_obj::closure::Closure::from_fn(1, |_args| lean_obj::Obj::boxed(0));
    let ty =
        lean_calls::lean::elab::term::term_elab_m::level_m_var_to_param(m, ty, never.into_obj())?;
    let empty = {
        use lean_types::init::prelude::InhabitedApi as _;
        lean_calls::lean::util::collect_level_params::INST_INHABITED_STATE
            .get()
            .default()
            .clone()
    };
    let used_params =
        lean_calls::lean::util::collect_level_params::collect_level_params(empty, ty.clone())
            .params()
            .clone();
    let level_params = match crate::decl_util::sort_decl_level_params(
        scope_level_names,
        all_user_level_names.clone(),
        &used_params,
    )
    .view()
    {
        lean_types::init::prelude::ExceptView::Error { a0 } => {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            let msg = lean_calls::lean::message::of_format(Format::text(a0.clone()));
            lean_calls::lean::elab::declaration::throw_error_at_elab_axiom(m, &ax.stx, msg)?;
            return Ok(());
        }
        lean_types::init::prelude::ExceptView::Ok { a0 } => a0.clone(),
    };
    let ty = lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, ty)?;
    let decl = Declaration::axiom_decl(AxiomVal::mk(
        ConstantVal::mk(decl_name.clone(), level_params, ty.clone()),
        ax.modifiers.is_unsafe(),
    ));
    let (dn, ty2) = (decl_name.clone(), ty.clone());
    slean_core::rt::trace::trace(m, &name_of(&["Elab", "axiom"]), move || {
        MessageData::compose(
            MessageData::compose(
                lean_calls::lean::message::of_name(dn),
                lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(" : ")),
            ),
            lean_calls::lean::message::of_expr(ty2),
        )
    })?;
    lean_calls::lean::elab::term::term_elab_m::ensure_no_unassigned_m_vars(m, decl.clone())?;
    lean_calls::lean::add_decl::lean_add_decl(m.inner_mut().inner_mut(), decl.clone(), false)?;
    lean_calls::lean::elab::term::term_elab_m::apply_attributes_at(
        m,
        decl_name.clone(),
        attrs.clone(),
        0,
    )?;
    let env = m.inner().inner().env();
    if lean_calls::lean::compiler::extern_attr::is_extern(env, decl_name.clone()) {
        lean_calls::lean::core_m::compile_decl(m.inner_mut().inner_mut(), decl.clone(), true)?;
    }
    if let Some(doc) = doc_q.get().cloned() {
        lean_calls::lean::doc_string::add::add_doc_string(
            m,
            decl_name.clone(),
            ax.binders.clone(),
            doc,
        )?;
    }
    lean_calls::lean::elab::term::term_elab_m::apply_attributes_at(m, decl_name.clone(), attrs, 1)?;
    let (decl_id, dn) = (ax.decl_id.clone(), decl_name.clone());
    let info = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |m, _args| {
            (|| -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
                let c =
                    lean_calls::lean::elab::declaration::mk_const_with_level_params_at_elab_axiom(
                        m,
                        dn.clone(),
                    )?;
                lean_calls::lean::elab::term::term_elab_m::add_term_info_prime(
                    m,
                    decl_id.clone(),
                    c,
                    LOption::none(),
                    LOption::none(),
                    <Name as lean_types::init::prelude::NameApi>::anonymous(),
                    true,
                    false,
                )
            })()
            .map_err(|e| e.into_obj())
        },
    );
    lean_calls::lean::elab::declaration::with_save_info_context_at_elab_axiom(m, info.into_obj())?;
    lean_calls::lean::core_m::enable_realizations_for_const(
        m.inner_mut().inner_mut(),
        decl_name.clone(),
    )?;
    Ok(())
}

/// `elabMutual`: a `mutual` block of definitions or of inductive types (in the scope's exporting
/// context).
pub fn elab_mutual(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let is_public = crate::command::get_scope(m)?.is_public();
    let def_like = is_mutual_def_like(&stx);
    let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _args| {
            let elems = lean_calls::init::prelude::get_args(&get_arg(&stx, &Nat::from_u64(1)));
            if def_like {
                return lean_calls::lean::elab::mutual_def::command_elab_mutual_def(m, elems)
                    .map_err(|e| e.into_obj());
            }
            let stx2 = stx.clone();
            let act = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::CommandFamily>(
                0,
                move |m, _args| {
                    (|| -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
                if lean_calls::lean::elab::declaration::is_mutual_inductive_at_elab_mutual(m, &stx2)? {
                    let elems = lean_calls::init::prelude::get_args(&get_arg(&stx2, &Nat::from_u64(1)));
                    lean_calls::lean::elab::mutual_inductive::elab_mutual_inductive(m, elems)
                } else {
                    let msg = lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(
                        "invalid mutual block: either all elements of the block must be inductive/structure declarations, or they must all be definitions/theorems/abbrevs",
                    ));
                    lean_calls::lean::elab::builtin_command::throw_error_at_elab_module_doc(m, msg)
                }
            })()
            .map_err(|e| e.into_obj())
                },
            );
            lean_calls::lean::elab::command::without_command_incrementality::<lean_obj::Obj>(
                m,
                true,
                act.into_obj(),
            )
            .map_err(|e| e.into_obj())
        },
    );
    lean_calls::lean::elab::builtin_command::with_exporting_at_elab_with_exporting(
        m,
        k.into_obj(),
        is_public,
    )?;
    Ok(())
}

type MacroContext = lean_types::init::prelude::Context;
type MacroState = lean_types::init::prelude::State;
type MacroException = lean_types::init::prelude::Exception;
type MacroResult<T> = lean_types::init::prelude::Result<MacroException, MacroState, T>;

/// `Macro.throwError msg`: an error at the macro context's reference.
fn macro_error(ctx: &MacroContext, msg: String) -> MacroException {
    use lean_types::init::prelude::{ContextApi as _, ExceptionApi as _};
    MacroException::error(ctx.r#ref().clone(), lean_obj::LString::new(&msg))
}

/// [`ensure_valid_namespace`] as a Rust result.
fn ensure_valid_namespace_r(
    name: &Name,
    ctx: &MacroContext,
) -> core::result::Result<(), MacroException> {
    use lean_types::init::prelude::NameView;
    let show = |n: &Name| {
        lean_calls::init::data::to_string::name::to_string(n.clone(), true)
            .as_str()
            .to_string()
    };
    match name.view() {
        NameView::Str { pre, str: s } => {
            if s.as_str() == "_root_" {
                return Err(macro_error(
                    ctx,
                    format!(
                        "invalid namespace `{}`, `_root_` is a reserved namespace",
                        show(name)
                    ),
                ));
            }
            ensure_valid_namespace_r(pre, ctx)
        }
        NameView::Num { .. } => Err(macro_error(
            ctx,
            format!(
                "invalid namespace `{}`, it must not contain numeric parts",
                show(name)
            ),
        )),
        _ => Ok(()),
    }
}

/// `ensureValidNamespace name`: no `_root_` component and no numeric part.
pub fn ensure_valid_namespace(
    name: Name,
    ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<lean_obj::Obj> {
    use lean_types::init::prelude::ResultApi as _;
    match ensure_valid_namespace_r(&name, ctx) {
        Ok(()) => MacroResult::ok(lean_obj::Obj::boxed(0), st),
        Err(e) => MacroResult::error(e, st),
    }
}

static ROOT: LeanLazy<Name> = LeanLazy::new(|| crate::options::name_of(&["_root_"]));

/// `expandDeclNamespace? stx`: for `def Foo.Bla.f …`, the namespace `Foo.Bla` and the declaration
/// renamed `f` (none for a name under `_root_` or without a namespace).
pub fn expand_decl_namespace_q(
    stx: Syntax,
    ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<LOption<lean_types::Prod<Name, Syntax>>> {
    use lean_types::init::prelude::{MacroScopesViewApi as _, NameView, ResultApi as _};
    let Some(name) = get_decl_name_q(stx.clone()).get().cloned() else {
        return MacroResult::ok(LOption::none(), st);
    };
    if lean_calls::lean::data::name::is_prefix_of(ROOT.get(), &name) {
        let stripped =
            lean_calls::init::meta::defs::replace_prefix(name, ROOT.get(), &Name::anonymous());
        return match ensure_valid_namespace_r(&stripped, ctx) {
            Ok(()) => MacroResult::ok(LOption::none(), st),
            Err(e) => MacroResult::error(e, st),
        };
    }
    let scp_view = lean_calls::init::prelude::extract_macro_scopes(name);
    match scp_view.name().view() {
        NameView::Str {
            pre,
            str: short_name,
        } if !is_anonymous(pre) => {
            let pre = pre.clone();
            let short = lean_calls::init::prelude::mk_simple(short_name.clone());
            let new_name = lean_calls::init::prelude::review(scp_view.clone().with_name(short));
            let new_stx = lean_calls::lean::elab::declaration::set_decl_name(stx, new_name);
            MacroResult::ok(LOption::some(lean_types::Prod::new(pre, new_stx)), st)
        }
        _ => MacroResult::ok(LOption::none(), st),
    }
}

static NAMESPACE_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "namespace"]));
static END_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "end"]));
static NULL_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["null"]));

/// `expandNamespacedDeclaration stx`: `def Foo.Bla.f …` is `namespace Foo.Bla end_local_scope 2
/// def f … end Foo.Bla`, at the declaration's keyword.
pub fn expand_namespaced_declaration(
    stx: Syntax,
    ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<Syntax> {
    use lean_types::init::prelude::{
        ContextApi as _, ExceptionApi as _, ResultApi as _, ResultView, SyntaxApi as _,
    };
    let r = expand_decl_namespace_q(stx.clone(), ctx, st);
    let (res, st) = match r.view() {
        ResultView::Ok { a0, a1 } => (a0.clone(), a1.clone()),
        ResultView::Error { a0, a1 } => return MacroResult::error(a0.clone(), a1.clone()),
        _ => unreachable!("EStateM.Result has two constructors"),
    };
    let Some(p) = res.get().cloned() else {
        return MacroResult::error(MacroException::unsupported_syntax(), st);
    };
    let (ns, new_stx) = (p.fst().clone(), p.snd().clone());
    let depth = lean_calls::lean::data::name::get_num_parts(&ns);
    let decl_tk = arg(&arg(&stx, 1), 0);
    let ns_id = Syntax::from_obj(
        lean_calls::init::meta::defs::mk_ident_from(&decl_tk, ns, false).into_obj(),
    );
    let r = lean_calls::init::prelude::replace_ref(&decl_tk, ctx.r#ref());
    let info = lean_calls::init::prelude::from_ref(&r, false);
    let node =
        |k: &Name, args: Vec<Syntax>| Syntax::node(info.clone(), k.clone(), LArray::from_vec(args));
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let namespace = node(NAMESPACE_KIND.get(), vec![atom("namespace"), ns_id.clone()]);
    let end_local = Syntax::from_obj(
        lean_calls::lean::parser::command::end_local_scope_syntax(depth).into_obj(),
    );
    let end = node(
        END_KIND.get(),
        vec![
            atom("end"),
            node(NULL_KIND.get(), vec![ns_id, node(NULL_KIND.get(), vec![])]),
        ],
    );
    MacroResult::ok(
        node(NULL_KIND.get(), vec![namespace, end_local, new_stx, end]),
        st,
    )
}

static SECTION_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "section"]));
static SECTION_HEADER_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "sectionHeader"]));

/// `expandMutualPreamble stx`: a `mutual` block starting with preamble commands (`variable`,
/// `open`, …) is `section preamble mutual rest end end`.
pub fn expand_mutual_preamble(
    stx: Syntax,
    ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<Syntax> {
    use lean_types::init::prelude::{
        ContextApi as _, ExceptionApi as _, ResultApi as _, SourceInfoApi as _, SyntaxApi as _,
    };
    let Some(p) = split_mutual_preamble(lean_calls::init::prelude::get_args(&arg(&stx, 1)))
        .get()
        .cloned()
    else {
        return MacroResult::error(MacroException::unsupported_syntax(), st);
    };
    let (preamble, rest) = (p.fst().clone(), p.snd().clone());
    let info = lean_calls::init::prelude::from_ref(ctx.r#ref(), false);
    let node =
        |k: &Name, args: Vec<Syntax>| Syntax::node(info.clone(), k.clone(), LArray::from_vec(args));
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let e = node(NULL_KIND.get(), vec![]);
    // `(section)`
    let header = node(
        SECTION_HEADER_KIND.get(),
        vec![e.clone(), e.clone(), e.clone(), e.clone()],
    );
    let sec_cmd = node(SECTION_KIND.get(), vec![header, atom("section"), e.clone()]);
    let none = lean_types::init::prelude::SourceInfo::none();
    let new_mutual = lean_calls::init::syntax::set_arg(
        stx.clone(),
        &Nat::from_u64(1),
        Syntax::node(none.clone(), NULL_KIND.get().clone(), rest),
    );
    // `(end)`
    let end_cmd = node(END_KIND.get(), vec![atom("end"), e]);
    let mut all = vec![sec_cmd];
    all.extend(preamble.iter().cloned());
    all.push(new_mutual);
    all.push(end_cmd);
    MacroResult::ok(
        Syntax::node(none, NULL_KIND.get().clone(), LArray::from_vec(all)),
        st,
    )
}

static DECLARATION_KIND: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "declaration"]));

/// `expandMutualElement stx`: the macro-expanded elements of a `mutual` block (declarations are
/// left to the mutual elaborator), unsupported when none expands.
pub fn expand_mutual_element(
    stx: Syntax,
    ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<Syntax> {
    use lean_types::init::prelude::{
        ExceptionApi as _, ResultApi as _, ResultView, SourceInfoApi as _, SyntaxApi as _,
    };
    let mut st = st;
    let mut elems_new: Vec<Syntax> = Vec::new();
    let mut modified = false;
    for elem in lean_calls::init::prelude::get_args(&arg(&stx, 1)).iter() {
        if !lean_calls::init::prelude::is_of_kind(elem.clone(), DECLARATION_KIND.get()) {
            let r = lean_calls::init::prelude::expand_macro_q(elem.clone(), ctx, st);
            let (res, st2) = match r.view() {
                ResultView::Ok { a0, a1 } => (a0.clone(), a1.clone()),
                ResultView::Error { a0, a1 } => return MacroResult::error(a0.clone(), a1.clone()),
                _ => unreachable!("EStateM.Result has two constructors"),
            };
            st = st2;
            if let Some(elem_new) = res.get().cloned() {
                if lean_calls::init::prelude::is_of_kind(elem_new.clone(), NULL_KIND.get()) {
                    elems_new.extend(
                        lean_calls::init::prelude::get_args(&elem_new)
                            .iter()
                            .cloned(),
                    );
                } else {
                    elems_new.push(elem_new);
                }
                modified = true;
                continue;
            }
        }
        elems_new.push(elem.clone());
    }
    if modified {
        let node = Syntax::node(
            lean_types::init::prelude::SourceInfo::none(),
            NULL_KIND.get().clone(),
            LArray::from_vec(elems_new),
        );
        MacroResult::ok(
            lean_calls::init::syntax::set_arg(stx, &Nat::from_u64(1), node),
            st,
        )
    } else {
        MacroResult::error(MacroException::unsupported_syntax(), st)
    }
}

/// `expandMutualNamespace stx`: a `mutual` block whose declarations share a namespace is
/// `namespace ns mutual … end end ns` with the names made relative.
pub fn expand_mutual_namespace(
    stx: Syntax,
    ctx: &MacroContext,
    st: MacroState,
) -> MacroResult<Syntax> {
    use lean_types::init::prelude::{
        ContextApi as _, ExceptionApi as _, MacroScopesViewApi as _, ResultApi as _, ResultView,
        SourceInfoApi as _, SyntaxApi as _,
    };
    let mut st = st;
    let elems = lean_calls::init::prelude::get_args(&arg(&stx, 1));
    let mut nss: Vec<Name> = Vec::new();
    for elem in elems.iter() {
        let r = expand_decl_namespace_q(elem.clone(), ctx, st);
        let (res, st2) = match r.view() {
            ResultView::Ok { a0, a1 } => (a0.clone(), a1.clone()),
            ResultView::Error { a0, a1 } => return MacroResult::error(a0.clone(), a1.clone()),
            _ => unreachable!("EStateM.Result has two constructors"),
        };
        st = st2;
        match res.get() {
            None => return MacroResult::error(MacroException::unsupported_syntax(), st),
            Some(p) => nss.push(p.fst().clone()),
        }
    }
    let common = find_common_prefix(List::from_vec(nss));
    if is_anonymous(&common) {
        return MacroResult::error(MacroException::unsupported_syntax(), st);
    }
    let mut elems_new: Vec<Syntax> = Vec::new();
    for elem in elems.iter() {
        let Some(name) = get_decl_name_q(elem.clone()).get().cloned() else {
            // `unreachable!`: the action's default, `pure Syntax.missing`.
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &lean_obj::LString::new("Lean.Elab.Declaration"),
                &lean_obj::LString::new("Lean.Elab.Command.expandMutualNamespace"),
                Nat::from_u64(249),
                Nat::from_u64(41),
                &lean_obj::LString::new("unreachable code has been reached"),
            );
            elems_new.push(lean_calls::init::prelude::panic_core(
                lean_calls::init::prelude::INST_INHABITED_SYNTAX.get(),
                msg,
            ));
            continue;
        };
        let view = lean_calls::init::prelude::extract_macro_scopes(name);
        let replaced = lean_calls::init::meta::defs::replace_prefix(
            view.name().clone(),
            &common,
            &Name::anonymous(),
        );
        let name_new = lean_calls::init::prelude::review(view.with_name(replaced));
        elems_new.push(lean_calls::lean::elab::declaration::set_decl_name(
            elem.clone(),
            name_new,
        ));
    }
    let ns = Syntax::from_obj(
        lean_calls::init::meta::defs::mk_ident_from(&stx, common, false).into_obj(),
    );
    let stx_new = lean_calls::init::syntax::set_arg(
        stx,
        &Nat::from_u64(1),
        Syntax::node(
            lean_types::init::prelude::SourceInfo::none(),
            NULL_KIND.get().clone(),
            LArray::from_vec(elems_new),
        ),
    );
    // `(namespace $ns $(⟨stxNew⟩) end $ns)`
    let info = lean_calls::init::prelude::from_ref(ctx.r#ref(), false);
    let node =
        |k: &Name, args: Vec<Syntax>| Syntax::node(info.clone(), k.clone(), LArray::from_vec(args));
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let namespace = node(NAMESPACE_KIND.get(), vec![atom("namespace"), ns.clone()]);
    let end = node(
        END_KIND.get(),
        vec![
            atom("end"),
            node(NULL_KIND.get(), vec![ns, node(NULL_KIND.get(), vec![])]),
        ],
    );
    MacroResult::ok(node(NULL_KIND.get(), vec![namespace, stx_new, end]), st)
}

// ---------------------------------------------------------------------------------------------
// `elabDeclaration` (docstring track).

/// `elabDeclaration stx`: a definition-like declaration through `elabMutualDef` (with its
/// incrementality); an axiom or an inductive type with its modifiers elaborated, under its hashed
/// name as the quotation context.
pub fn elab_declaration(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::closure::Closure;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::monad::CommandFamily;
    let is_public = crate::command::get_scope(m)?.is_public();
    let k = Closure::from_monadic_fn::<CommandFamily>(0, move |m, _| {
        let modifiers = arg(&stx, 0);
        let decl = arg(&stx, 1);
        if crate::def_view::is_def_like(decl.clone()) {
            return crate::mutual_def::command_elab_mutual_def(
                m,
                LArray::from_vec(vec![stx.clone()]),
            )
            .map(|_| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj());
        }
        let stx2 = stx.clone();
        let act = Closure::from_monadic_fn::<CommandFamily>(0, move |m, _| {
            let hint = get_decl_name_q(stx2.clone())
                .get()
                .map(|n| lean_types::Boxed::new(lean_calls::lean::data::name::hash_ex(n.clone())));
            let hint = match hint {
                Some(h) => LOption::some(h),
                None => LOption::none(),
            };
            let (modifiers, decl) = (modifiers.clone(), decl.clone());
            let body = Closure::from_monadic_fn::<CommandFamily>(0, move |m, _| {
                elab_declaration_body(m, modifiers.clone(), decl.clone())
                    .map(|_| lean_obj::Obj::boxed(0))
                    .map_err(|e| e.into_obj())
            });
            crate::command::with_init_quot_context(m, hint, body.into_obj())
                .map(|_| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        });
        lean_calls::lean::elab::command::without_command_incrementality::<lean_obj::Obj>(
            m,
            true,
            act.into_obj(),
        )
        .map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::builtin_command::with_exporting_at_elab_with_exporting(
        m,
        k.into_obj(),
        is_public,
    )?;
    Ok(())
}

/// `elabDeclaration`'s body under its quotation context: the modifiers (`meta` in a meta section),
/// then the axiom or inductive type, exported when the modifiers are inferred public.
fn elab_declaration_body(
    m: &mut lean_types::monad::CommandM<'_>,
    modifiers: Syntax,
    decl: Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::closure::Closure;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::elab::decl_modifiers::{ComputeKind, ModifiersApi as _};
    use lean_types::monad::CommandFamily;
    let mut modifiers =
        lean_calls::lean::elab::mutual_inductive::elab_modifiers_at_elab_mutual_inductive(
            m,
            lean_types::init::prelude::TSyntax::mk(modifiers),
            false,
        )?;
    if crate::command::get_scope(m)?.is_meta() && modifiers.compute_kind() == ComputeKind::Regular {
        modifiers = modifiers.with_compute_kind(ComputeKind::Meta);
    }
    let env = m.with_state(|s| s.env().clone());
    let exporting =
        lean_calls::lean::elab::decl_modifiers::modifiers_is_inferred_public(&env, &modifiers);
    let k = Closure::from_monadic_fn::<CommandFamily>(0, move |m, _| {
        let decl_kind = kind(&decl);
        let r = if name_beq(&decl_kind, &cmd("axiom")) {
            elab_axiom(m, modifiers.clone(), decl.clone())
        } else if name_beq(&decl_kind, &cmd("inductive"))
            || name_beq(&decl_kind, &cmd("coinductive"))
            || name_beq(&decl_kind, &cmd("classInductive"))
            || name_beq(&decl_kind, &cmd("structure"))
        {
            lean_calls::lean::elab::mutual_inductive::elab_inductive(
                m,
                modifiers.clone(),
                decl.clone(),
            )
            .map(drop)
        } else {
            lean_calls::lean::elab::command::command_throw_error(
                m,
                lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(
                    "unexpected declaration",
                )),
            )
            .map(drop)
        };
        r.map(|_| lean_obj::Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::builtin_command::with_exporting_at_elab_with_exporting(
        m,
        k.into_obj(),
        exporting,
    )?;
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// `elabAttr` (docstring track).

/// `elabAttr stx`: `attribute [$attrs,*] $ids*` — the attributes applied to (and `-attr`s erased
/// from) each named declaration.
pub fn elab_attr(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::monad::TermFamily;
    let mut attr_insts: Vec<Syntax> = Vec::new();
    let mut to_erase: Vec<Name> = Vec::new();
    for attr_kind_stx in lean_calls::init::meta::defs::get_sep_args(&arg(&stx, 2)).iter() {
        if name_beq(&kind(attr_kind_stx), &cmd("eraseAttr")) {
            let attr_name = lean_calls::init::prelude::erase_macro_scopes(
                &lean_calls::init::prelude::get_id(&arg(attr_kind_stx, 1)),
            );
            let env = m.with_state(|s| s.env().clone());
            if lean_calls::lean::attributes::is_attribute(env, &attr_name) {
                to_erase.push(attr_name);
            } else {
                let s = |t: &str| {
                    lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(t))
                };
                let msg = lean_types::lean::message::MessageData::compose(
                    lean_types::lean::message::MessageData::compose(
                        s("unknown attribute ["),
                        lean_calls::lean::message::of_name(attr_name),
                    ),
                    s("]"),
                );
                lean_calls::lean::elab::guard_msgs::log_error_at_elab_guard_msgs(
                    m,
                    attr_kind_stx,
                    msg,
                )?;
            }
        } else {
            attr_insts.push(attr_kind_stx.clone());
        }
    }
    let attrs = lean_calls::lean::elab::declaration::elab_attrs_at_elab_declaration(
        m,
        &LArray::from_vec(attr_insts),
    )?;
    let to_erase = LArray::from_vec(to_erase);
    for ident in lean_calls::init::prelude::get_args(&arg(&stx, 4)).iter() {
        let r = ident.clone();
        let (ident, attrs, to_erase) = (ident.clone(), attrs.clone(), to_erase.clone());
        let k = Closure::from_monadic_fn::<TermFamily>(0, move |t, _| {
            elab_attr_ident(t, &ident, &attrs, &to_erase)
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        });
        crate::builtin_command::with_ref_cmd(m, &r, |m| {
            lean_calls::lean::elab::command::lift_term_elab_m::<lean_obj::Obj>(m, k.into_obj())
        })?;
    }
    Ok(())
}

/// `elabAttr`'s per-declaration part (under `liftTermElabM`, at the identifier): the declaration
/// resolved (a built-in simproc's name also accepted), the attributes applied and erased, and a
/// non-local attribute on an imported declaration recorded for Shake.
fn elab_attr_ident(
    t: &mut lean_types::monad::TermM<'_>,
    ident: &Syntax,
    attrs: &LArray<lean_types::lean::elab::attributes::Attribute>,
    to_erase: &LArray<Name>,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::lean::attributes::AttributeKind;
    use lean_types::lean::elab::attributes::AttributeApi as _;
    use lean_types::monad::TermFamily;
    // HACK (Lean's): allows `attribute` to disable built-in simprocs.
    let decl_names = match lean_calls::lean::elab::info_tree::main::realize_global_const_with_infos(
        t.inner_mut().inner_mut(),
        ident.clone(),
        LOption::none(),
    ) {
        Ok(ns) => ns,
        Err(ex)
            if !lean_calls::lean::exception::is_interrupt(&ex)
                && !lean_calls::lean::core_m::is_runtime(ex.clone()) =>
        {
            let name = lean_calls::init::prelude::erase_macro_scopes(
                &lean_calls::init::prelude::get_id(ident),
            );
            if lean_calls::lean::meta::tactic::simp::simproc::is_builtin_simproc(
                t.inner_mut().inner_mut(),
                &name,
            )? {
                lean_types::List::from_vec(vec![name])
            } else {
                lean_calls::lean::elab::builtin_term::throw_unknown_constant_at_elab_value_of(
                    t, ident, name,
                )?;
                unreachable!("throwUnknownConstantAt returned")
            }
        }
        Err(ex) => return Err(ex),
    };
    let decl_name = lean_calls::lean::elab::declaration::ensure_non_ambiguous_at_elab_attr(
        t,
        ident.clone(),
        decl_names,
    )?;
    let exporting = !lean_calls::lean::private_name::is_private_name(&decl_name)
        && attrs.iter().any(|a| a.kind() != AttributeKind::Local);
    let n = decl_name.clone();
    let rec = Closure::from_monadic_fn::<TermFamily>(0, move |t, _| {
        lean_calls::lean::elab::doc_string::builtin::term_record_extra_mod_use_from_decl(
            t,
            n.clone(),
            false,
        )
        .map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::term::term_elab_m::with_exporting_at_apply_attributes_core(
        t,
        rec.into_obj(),
        exporting,
    )?;
    lean_calls::lean::elab::term::term_elab_m::apply_attributes(
        t,
        decl_name.clone(),
        attrs.clone(),
    )?;
    for attr_name in to_erase.iter() {
        lean_calls::lean::attributes::erase(
            t.inner_mut().inner_mut(),
            decl_name.clone(),
            attr_name.clone(),
        )?;
    }
    let env = {
        use lean_types::lean::core_m::StateApi as _;
        t.inner().inner().with_state(|s| s.env().clone())
    };
    if lean_calls::lean::environment::is_imported_const(&env, &decl_name) {
        // A non-local attribute on an imported declaration: an indirect reference for Shake.
        if let Some(attr) = attrs.iter().find(|a| a.kind() != AttributeKind::Local) {
            let kind =
                lean_calls::init::data::to_string::name::to_string(attr.name().clone(), true);
            lean_calls::lean::elab::declaration::record_indirect_mod_use_at_elab_attr(
                t, kind, decl_name,
            )?;
        }
    }
    Ok(())
}
