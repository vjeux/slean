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
    // `panic msg` at `Syntax`: the message reported, `default` (`Syntax.missing`) returned.
    let default = lean_types::init::prelude::Inhabited::<Syntax>::from_obj(
        <Syntax as lean_types::init::prelude::SyntaxApi>::missing().into_obj(),
    );
    lean_calls::init::prelude::panic_core(&default, msg)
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
    let ax = SharedAxiom {
        modifiers: lean_obj::Shared::new(modifiers),
        stx: lean_obj::Shared::new(stx),
        decl_id: lean_obj::Shared::new(decl_id),
        binders: lean_obj::Shared::new(binders),
        type_stx: lean_obj::Shared::new(type_stx),
        vars: lean_obj::Shared::new(LArray::new()),
    };
    let elab_fn =
        crate::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(1, move |m, args| {
            let vars = LArray::<lean_types::lean::expr::Expr>::from_obj(args[0].clone());
            let ax = AxiomElab { vars, ..ax.get() };
            elab_axiom_body(m, std::rc::Rc::new(ax))
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        });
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

/// An [`AxiomElab`] marked multi-threaded, for the Lean closures that capture it.
struct SharedAxiom {
    modifiers: lean_obj::Shared<lean_types::lean::elab::decl_modifiers::Modifiers>,
    stx: lean_obj::Shared<Syntax>,
    decl_id: lean_obj::Shared<Syntax>,
    binders: lean_obj::Shared<Syntax>,
    type_stx: lean_obj::Shared<Syntax>,
    vars: lean_obj::Shared<LArray<lean_types::lean::expr::Expr>>,
}

impl SharedAxiom {
    fn new(ax: &AxiomElab) -> SharedAxiom {
        SharedAxiom {
            modifiers: lean_obj::Shared::new(ax.modifiers.clone()),
            stx: lean_obj::Shared::new(ax.stx.clone()),
            decl_id: lean_obj::Shared::new(ax.decl_id.clone()),
            binders: lean_obj::Shared::new(ax.binders.clone()),
            type_stx: lean_obj::Shared::new(ax.type_stx.clone()),
            vars: lean_obj::Shared::new(ax.vars.clone()),
        }
    }

    fn get(&self) -> AxiomElab {
        AxiomElab {
            modifiers: self.modifiers.get().clone(),
            stx: self.stx.get().clone(),
            decl_id: self.decl_id.get().clone(),
            binders: self.binders.get().clone(),
            type_stx: self.type_stx.get().clone(),
            vars: self.vars.get().clone(),
        }
    }
}

/// The `runTermElabM` body of `elabAxiom`.
fn elab_axiom_body(
    m: &mut lean_types::monad::TermM<'_>,
    ax: std::rc::Rc<AxiomElab>,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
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
    crate::log::add_declaration_ranges_for_builtin(
        m,
        decl_name.clone(),
        Syntax::from_obj(ax.modifiers.stx().clone().into_obj()),
        ax.stx.clone(),
    );
    let deprecated = ax.modifiers.attrs().iter().any(|a| {
        lean_containers::name::quick_cmp(a.name(), &name_of(&["deprecated"]))
            == std::cmp::Ordering::Equal
    });
    // `elabBinders binders.getArgs fun xs => ...`
    let (ax2, dn, sl, ul, dq) = (
        SharedAxiom::new(&ax),
        lean_obj::Shared::new(decl_name.clone()),
        lean_obj::Shared::new(scope_level_names.clone()),
        lean_obj::Shared::new(all_user_level_names.clone()),
        lean_obj::Shared::new(doc_q.clone()),
    );
    let main = crate::port_util::closure_monadic_fn::<TermFamily>(1, move |m, args| {
        let xs = LArray::<lean_types::lean::expr::Expr>::from_obj(args[0].clone());
        elab_axiom_main(m, &ax2.get(), sl.get(), ul.get(), dn.get(), dq.get(), xs)
            .map(|()| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj())
    });
    let main = lean_obj::Shared::new(main.into_obj());
    let binder_args = lean_obj::Shared::new(lean_calls::init::prelude::get_args(&ax.binders));
    let with_binders = crate::port_util::closure_monadic_fn::<TermFamily>(0, move |m, _args| {
        lean_calls::lean::elab::binders::elab_binders::<lean_obj::Obj>(
            m,
            binder_args.get().clone(),
            main.get().clone(),
        )
        .map_err(|e| e.into_obj())
    });
    let with_binders = lean_obj::Shared::new(with_binders.into_obj());
    let ul2 = lean_obj::Shared::new(all_user_level_names.clone());
    let with_levels = crate::port_util::closure_monadic_fn::<TermFamily>(0, move |m, _args| {
        lean_calls::lean::elab::term::term_elab_m::with_level_names::<lean_obj::Obj>(
            m,
            ul2.get().clone(),
            with_binders.get().clone(),
        )
        .map_err(|e| e.into_obj())
    });
    let with_levels = lean_obj::Shared::new(with_levels.into_obj());
    // `withDeprecationContextFromAttrs modifiers.attrs <| withDeclName declName <| ...`
    let dn2 = lean_obj::Shared::new(decl_name.clone());
    let with_decl = crate::port_util::closure_monadic_fn::<TermFamily>(0, move |m, _args| {
        if deprecated {
            let ctx = m.ctx().clone().with_check_deprecated(false);
            m.with_ctx(&ctx, |m| {
                crate::term::term_elab_m::with_decl_name(
                    m,
                    dn2.get().clone(),
                    with_levels.get().clone(),
                )
            })
        } else {
            crate::term::term_elab_m::with_decl_name(
                m,
                dn2.get().clone(),
                with_levels.get().clone(),
            )
        }
        .map_err(|e| e.into_obj())
    });
    let with_decl = lean_obj::Shared::new(with_decl.into_obj());
    let short_name = lean_obj::Shared::new(short_name);
    let pred = crate::port_util::closure_fn(1, move |args| {
        let n = Name::from_obj(args[0].clone());
        lean_obj::Obj::boxed(
            (lean_containers::name::quick_cmp(short_name.get(), &n) == std::cmp::Ordering::Equal)
                as usize,
        )
    });
    let pred = lean_obj::Shared::new(pred.into_obj());
    let forbidden = crate::port_util::closure_monadic_fn::<TermFamily>(0, move |m, _args| {
        lean_calls::lean::elab::term::term_elab_m::with_auto_bound_implicit_forbidden_pred::<
            lean_obj::Obj,
        >(m, pred.get().clone(), with_decl.get().clone())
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
    let never = crate::port_util::closure_fn(1, |_args| lean_obj::Obj::boxed(0));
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
            crate::log::term_throw_error_at::<lean_obj::Obj>(m, &ax.stx, msg)?;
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
    let (decl_id, dn) = (
        lean_obj::Shared::new(ax.decl_id.clone()),
        lean_obj::Shared::new(decl_name.clone()),
    );
    let info = crate::port_util::closure_monadic_fn::<lean_types::monad::TermFamily>(
        0,
        move |m, _args| {
            let (decl_id, dn) = (decl_id.get(), dn.get());
            (|| -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
                let c = crate::log::term_mk_const_with_level_params(m, &dn)?;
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
    crate::log::term_with_save_info_context(m, info.into_obj())?;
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
    let stx = lean_obj::Shared::new(stx);
    let k = crate::port_util::closure_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _args| {
            let elems = lean_calls::init::prelude::get_args(&get_arg(stx.get(), &Nat::from_u64(1)));
            if def_like {
                return lean_calls::lean::elab::mutual_def::command_elab_mutual_def(m, elems)
                    .map_err(|e| e.into_obj());
            }
            let stx2 = stx.clone();
            let act = crate::port_util::closure_monadic_fn::<lean_types::monad::CommandFamily>(
                0,
                move |m, _args| {
                    (|| -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
                if crate::log::is_mutual_inductive(m, stx2.get()) {
                    let elems = lean_calls::init::prelude::get_args(&get_arg(stx2.get(), &Nat::from_u64(1)));
                    lean_calls::lean::elab::mutual_inductive::elab_mutual_inductive(m, elems)
                } else {
                    let msg = lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(
                        "invalid mutual block: either all elements of the block must be inductive/structure declarations, or they must all be definitions/theorems/abbrevs",
                    ));
                    crate::log::throw_error::<lean_obj::Obj>(m, msg)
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
    crate::log::with_exporting(m, k.into_obj(), is_public)?;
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
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::monad::CommandFamily;
    let is_public = crate::command::get_scope(m)?.is_public();
    let stx = lean_obj::Shared::new(stx);
    let k = crate::port_util::closure_monadic_fn::<CommandFamily>(0, move |m, _| {
        let modifiers = arg(stx.get(), 0);
        let decl = arg(stx.get(), 1);
        if crate::def_view::is_def_like(decl.clone()) {
            return crate::mutual_def::command_elab_mutual_def(
                m,
                LArray::from_vec(vec![stx.get().clone()]),
            )
            .map(|_| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj());
        }
        let stx2 = stx.clone();
        let (modifiers, decl) = (
            lean_obj::Shared::new(modifiers),
            lean_obj::Shared::new(decl),
        );
        let act = crate::port_util::closure_monadic_fn::<CommandFamily>(0, move |m, _| {
            let hint = get_decl_name_q(stx2.get().clone())
                .get()
                .map(|n| lean_types::Boxed::new(lean_calls::lean::data::name::hash_ex(n.clone())));
            let hint = match hint {
                Some(h) => LOption::some(h),
                None => LOption::none(),
            };
            let (modifiers, decl) = (modifiers.clone(), decl.clone());
            let body = crate::port_util::closure_monadic_fn::<CommandFamily>(0, move |m, _| {
                elab_declaration_body(m, modifiers.get().clone(), decl.get().clone())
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
    crate::log::with_exporting(m, k.into_obj(), is_public)?;
    Ok(())
}

/// `elabDeclaration`'s body under its quotation context: the modifiers (`meta` in a meta section),
/// then the axiom or inductive type, exported when the modifiers are inferred public.
fn elab_declaration_body(
    m: &mut lean_types::monad::CommandM<'_>,
    modifiers: Syntax,
    decl: Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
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
    let (modifiers, decl) = (
        lean_obj::Shared::new(modifiers),
        lean_obj::Shared::new(decl),
    );
    let k = crate::port_util::closure_monadic_fn::<CommandFamily>(0, move |m, _| {
        let (modifiers, decl) = (modifiers.get(), decl.get());
        let decl_kind = kind(decl);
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
    crate::log::with_exporting(m, k.into_obj(), exporting)?;
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// `elabAttr` (docstring track).

/// `elabAttr stx`: `attribute [$attrs,*] $ids*` — the attributes applied to (and `-attr`s erased
/// from) each named declaration.
pub fn elab_attr(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: &Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::monad::TermFamily;
    let mut attr_insts: Vec<Syntax> = Vec::new();
    let mut to_erase: Vec<Name> = Vec::new();
    for attr_kind_stx in lean_calls::init::meta::defs::get_sep_args(&arg(stx, 2)).iter() {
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
                slean_core::rt::log::log_at(
                    m,
                    attr_kind_stx,
                    msg,
                    lean_types::lean::message::MessageSeverity::Error,
                    false,
                )?;
            }
        } else {
            attr_insts.push(attr_kind_stx.clone());
        }
    }
    let attrs = elab_attrs_cmd(m, &attr_insts)?;
    let to_erase = LArray::from_vec(to_erase);
    for ident in lean_calls::init::prelude::get_args(&arg(stx, 4)).iter() {
        let r = ident.clone();
        let (ident, attrs, to_erase) = (
            lean_obj::Shared::new(ident.clone()),
            lean_obj::Shared::new(attrs.clone()),
            lean_obj::Shared::new(to_erase.clone()),
        );
        let k = crate::port_util::closure_monadic_fn::<TermFamily>(0, move |t, _| {
            elab_attr_ident(t, ident.get(), attrs.get(), to_erase.get())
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
                return crate::term_dicts::throw_unknown_constant_at(t, ident.clone(), name);
            }
        }
        Err(ex) => return Err(ex),
    };
    let decl_name = crate::log::term_ensure_non_ambiguous(t, ident.clone(), decl_names)?;
    let exporting = !lean_calls::lean::private_name::is_private_name(&decl_name)
        && attrs.iter().any(|a| a.kind() != AttributeKind::Local);
    let n = lean_obj::Shared::new(decl_name.clone());
    let rec = crate::port_util::closure_monadic_fn::<TermFamily>(0, move |t, _| {
        crate::term_dicts::record_extra_mod_use_from_decl(t, n.get().clone(), false)
            .map(|()| lean_obj::Obj::boxed(0))
            .map_err(|e| e.into_obj())
    });
    crate::term::term_elab_m::with_exporting(t, rec.into_obj(), exporting)?;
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
            crate::log::term_record_indirect_mod_use(t, kind, decl_name)?;
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// `elabInitialize` (docstring track).

/// The quotation helpers of `elabInitialize`: nodes and atoms at one source info, identifiers
/// under the command's macro scope.
struct InitQuot {
    info: lean_types::init::prelude::SourceInfo,
    main_module: Name,
    scope: lean_obj::Nat,
}

impl InitQuot {
    fn new(
        m: &mut lean_types::monad::CommandM<'_>,
    ) -> core::result::Result<Self, lean_types::lean::exception::Exception> {
        use lean_types::lean::elab::command::ContextApi as _;
        let r = crate::command::get_ref(m)?;
        let info = lean_calls::init::prelude::from_ref(&r, false);
        let scope = m.ctx().curr_macro_scope().clone();
        let main_module = match m.ctx().quot_context_q().get() {
            Some(n) => n.clone(),
            None => m.with_state(|s| {
                use lean_types::lean::elab::command::StateApi as _;
                lean_calls::lean::environment::main_module(s.env())
            }),
        };
        Ok(InitQuot {
            info,
            main_module,
            scope,
        })
    }
    fn atom(&self, s: &str) -> Syntax {
        use lean_types::init::prelude::SyntaxApi as _;
        Syntax::atom(self.info.clone(), lean_obj::LString::new(s))
    }
    fn node(&self, k: &Name, args: Vec<Syntax>) -> Syntax {
        use lean_types::init::prelude::SyntaxApi as _;
        Syntax::node(self.info.clone(), k.clone(), LArray::from_vec(args))
    }
    fn null(&self, args: Vec<Syntax>) -> Syntax {
        self.node(&name_of(&["null"]), args)
    }
    /// The hygienic identifier `n` with its pre-resolutions.
    fn ident(&self, s: &str, pre: Vec<lean_types::init::prelude::Preresolved>) -> Syntax {
        use lean_types::init::prelude::SyntaxApi as _;
        let n = name_of(&[s]);
        let raw = lean_calls::init::prelude::to_raw_substring_prime(lean_obj::LString::new(s));
        let val = lean_calls::init::prelude::lean_add_macro_scope(
            self.main_module.clone(),
            n,
            self.scope.clone(),
        );
        Syntax::ident(self.info.clone(), raw, val, lean_types::List::from_vec(pre))
    }
    /// A keyword node `kind[atom]` whose atom is the given token's (`meta%$tk`, `unsafe%$tk`).
    fn token_node(&self, k: &Name, s: &str, tk: &Syntax) -> Syntax {
        use lean_types::init::prelude::SyntaxApi as _;
        let a = Syntax::atom(
            lean_calls::init::prelude::from_ref(tk, true),
            lean_obj::LString::new(s),
        );
        self.node(k, vec![a])
    }
    /// `attrInstance` of the simple attribute `name args`.
    fn simple_attr(&self, name: Syntax, args: Vec<Syntax>) -> Syntax {
        self.node(
            &name_of(&["Lean", "Parser", "Term", "attrInstance"]),
            vec![
                self.node(
                    &name_of(&["Lean", "Parser", "Term", "attrKind"]),
                    vec![self.null(vec![])],
                ),
                self.node(
                    &name_of(&["Lean", "Parser", "Attr", "simple"]),
                    vec![name, self.null(args)],
                ),
            ],
        )
    }
    /// `IO $ty` (the `IO` identifier pre-resolved as Lean's own quotation does).
    fn io_app(&self, ty: Syntax) -> Syntax {
        use lean_types::init::prelude::{Preresolved, PreresolvedApi as _};
        let io = self.ident(
            "IO",
            vec![
                Preresolved::decl(name_of(&["IO"]), lean_types::List::from_vec(vec![])),
                Preresolved::namespace(name_of(&["Lean", "IO"])),
            ],
        );
        self.node(
            &name_of(&["Lean", "Parser", "Term", "app"]),
            vec![io, self.null(vec![ty])],
        )
    }
    /// `def initFn : IO $ty := $val`'s `def` node (no deriving clause).
    fn init_fn_def(&self, ty: Syntax, val: Syntax) -> Syntax {
        let cmd = |s: &str| name_of(&["Lean", "Parser", "Command", s]);
        let term = |s: &str| name_of(&["Lean", "Parser", "Term", s]);
        let decl_id = self.node(
            &cmd("declId"),
            vec![self.ident("initFn", vec![]), self.null(vec![])],
        );
        let sig = self.node(
            &cmd("optDeclSig"),
            vec![
                self.null(vec![]),
                self.null(vec![
                    self.node(&term("typeSpec"), vec![self.atom(":"), self.io_app(ty)]),
                ]),
            ],
        );
        let suffix = self.node(
            &name_of(&["Lean", "Parser", "Termination", "suffix"]),
            vec![self.null(vec![]), self.null(vec![])],
        );
        let body = self.node(
            &cmd("declValSimple"),
            vec![self.atom(":="), val, suffix, self.null(vec![])],
        );
        self.node(
            &cmd("definition"),
            vec![self.atom("def"), decl_id, sig, body, self.null(vec![])],
        )
    }
    /// `do $doSeq`.
    fn do_term(&self, do_seq: Syntax) -> Syntax {
        self.node(
            &name_of(&["Lean", "Parser", "Term", "do"]),
            vec![self.atom("do"), do_seq],
        )
    }
}

/// The parts of `declModifiersT| $[$doc?:docComment]? $[@[$attrs?,*]]? $(vis?)? $[meta%$meta?]?
/// $[unsafe%$unsafe?]?`: `None` when the modifiers have another shape.
struct InitModifiers {
    doc_q: Option<Syntax>,
    /// The attributes' separated array (elements and separators).
    attrs_q: Option<Vec<Syntax>>,
    vis_q: Option<Syntax>,
    meta_q: Option<Syntax>,
    unsafe_q: Option<Syntax>,
}

fn init_modifiers(stx: &Syntax) -> Option<InitModifiers> {
    let is = |s: &Syntax, k: &Name| lean_calls::init::prelude::is_of_kind(s.clone(), k);
    let none = |s: &Syntax| lean_calls::init::meta::defs::is_none(s);
    let null_n =
        |s: &Syntax, n: u64| lean_calls::init::prelude::matches_null(s.clone(), &Nat::from_u64(n));
    let cmd = |s: &str| name_of(&["Lean", "Parser", "Command", s]);
    // `$[x]?` at `stx[i]` whose single element has kind `k`: its part `j`, or the whole element.
    let opt = |i: u64, k: &Name, part: Option<u64>| -> Option<Option<Syntax>> {
        let a = arg(stx, i);
        if none(&a) {
            return Some(None);
        }
        if !null_n(&a, 1) {
            return None;
        }
        let e = arg(&a, 0);
        if !is(&e, k) {
            return None;
        }
        Some(Some(match part {
            Some(j) => arg(&e, j),
            None => e,
        }))
    };
    let doc_q = opt(0, &cmd("docComment"), None)?;
    let attrs_q = opt(
        1,
        &name_of(&["Lean", "Parser", "Term", "attributes"]),
        Some(1),
    )?
    .map(|s| {
        lean_calls::init::prelude::get_args(&s)
            .iter()
            .cloned()
            .collect()
    });
    if !null_n(&arg(stx, 3), 0) {
        return None;
    }
    let vis = arg(stx, 2);
    let meta_q = opt(4, &cmd("meta"), Some(0))?;
    let unsafe_q = opt(5, &cmd("unsafe"), Some(0))?;
    if !null_n(&arg(stx, 6), 0) {
        return None;
    }
    let vis_q = lean_calls::init::prelude::get_optional_q(&vis)
        .get()
        .cloned();
    Some(InitModifiers {
        doc_q,
        attrs_q,
        vis_q,
        meta_q,
        unsafe_q,
    })
}

/// `elabInitialize stx`: `initialize`/`builtin_initialize` — with `id : type ←`, an opaque `id`
/// initialized by a private `initFn` running the block; without, the block as a private
/// `initFn` tagged `init` (or `builtin_init`).
pub fn elab_initialize(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let unsupported = || Err(crate::exception::unsupported_syntax_exception());
    let is = |s: &Syntax, k: &Name| lean_calls::init::prelude::is_of_kind(s.clone(), k);
    if !is(&stx, &cmd("initialize")) {
        return unsupported();
    }
    let decl_modifiers = arg(&stx, 0);
    if !is(&decl_modifiers, &cmd("declModifiers")) {
        return unsupported();
    }
    let kw = arg(&stx, 1);
    if !is(&kw, &cmd("initializeKeyword")) {
        return unsupported();
    }
    // `$[$id? : $type? ←]?`
    let a = arg(&stx, 2);
    let (id_q, type_q) = if lean_calls::init::meta::defs::is_none(&a) {
        (None, None)
    } else if lean_calls::init::prelude::matches_null(a.clone(), &Nat::from_u64(3)) {
        let spec = arg(&a, 1);
        if !is(&spec, &name_of(&["Lean", "Parser", "Term", "typeSpec"])) {
            return unsupported();
        }
        (Some(arg(&a, 0)), Some(arg(&spec, 1)))
    } else {
        return unsupported();
    };
    let do_seq = arg(&stx, 3);
    let is_public = crate::command::get_scope(m)?.is_public();
    let attr_name = if lean_calls::init::meta::defs::is_token(
        lean_obj::LString::new("initialize"),
        arg(&kw, 0),
    ) {
        name_of(&["init"])
    } else {
        name_of(&["builtin_init"])
    };
    let attr_id = {
        use lean_types::init::prelude::TSyntaxApi as _;
        lean_calls::init::meta::defs::mk_ident_from(&stx, attr_name, false)
            .raw()
            .clone()
    };
    let (id_q, type_q) = (
        id_q.map(lean_obj::Shared::new),
        type_q.map(lean_obj::Shared::new),
    );
    let (decl_modifiers, attr_id, do_seq) = (
        lean_obj::Shared::new(decl_modifiers),
        lean_obj::Shared::new(attr_id),
        lean_obj::Shared::new(do_seq),
    );
    let k =
        crate::port_util::closure_monadic_fn::<lean_types::monad::CommandFamily>(0, move |m, _| {
            let (decl_modifiers, attr_id, do_seq) =
                (decl_modifiers.get(), attr_id.get(), do_seq.get());
            let r = match (&id_q, &type_q) {
                (Some(id), Some(ty)) => {
                    elab_initialize_named(m, decl_modifiers, attr_id, id.get(), ty.get(), do_seq)
                }
                _ => elab_initialize_unnamed(m, decl_modifiers, attr_id, do_seq),
            };
            r.map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        });
    crate::log::with_exporting(m, k.into_obj(), is_public)?;
    Ok(())
}

/// The "invalid initialization command" error at the modifiers.
fn invalid_init_modifiers<T>(
    m: &mut lean_types::monad::CommandM<'_>,
    decl_modifiers: &Syntax,
) -> core::result::Result<T, lean_types::lean::exception::Exception> {
    let msg = lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(
        "invalid initialization command, unexpected modifiers",
    ));
    crate::syntax::throw_error_at_cmd(m, decl_modifiers, msg)
}

/// `initialize id : type ← doSeq`.
fn elab_initialize_named(
    m: &mut lean_types::monad::CommandM<'_>,
    decl_modifiers: &Syntax,
    attr_id: &Syntax,
    id: &Syntax,
    ty: &Syntax,
    do_seq: &Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let Some(mods) = init_modifiers(decl_modifiers) else {
        return invalid_init_modifiers(m, decl_modifiers);
    };
    let cmd = |s: &str| name_of(&["Lean", "Parser", "Command", s]);
    let term = |s: &str| name_of(&["Lean", "Parser", "Term", s]);
    // `$[$doc?:docComment]? @[$attrId:ident initFn, $(attrs?.getD ∅),*] $(vis?)? $[meta%$meta?]?
    // opaque $id : $type`
    let def_stx = {
        let q = InitQuot::new(m)?;
        let mut attr_elems = vec![
            q.simple_attr(attr_id.clone(), vec![q.ident("initFn", vec![])]),
            q.atom(","),
        ];
        attr_elems.extend(mods.attrs_q.clone().unwrap_or_default());
        let attrs = q.null(vec![q.node(
            &term("attributes"),
            vec![q.atom("@["), q.null(attr_elems), q.atom("]")],
        )]);
        let doc = q.null(mods.doc_q.iter().cloned().collect());
        let vis = q.null(mods.vis_q.iter().cloned().collect());
        let meta = q.null(
            mods.meta_q
                .iter()
                .map(|tk| q.token_node(&cmd("meta"), "meta", tk))
                .collect(),
        );
        let modifiers = q.node(
            &cmd("declModifiers"),
            vec![
                doc,
                attrs,
                vis,
                q.null(vec![]),
                meta,
                q.null(vec![]),
                q.null(vec![]),
            ],
        );
        let decl_id = {
            use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, SyntaxApi as _};
            let none = SourceInfo::none();
            Syntax::node(
                none.clone(),
                cmd("declId"),
                LArray::from_vec(vec![
                    id.clone(),
                    Syntax::node(none, name_of(&["null"]), LArray::from_vec(vec![])),
                ]),
            )
        };
        let sig = q.node(
            &cmd("declSig"),
            vec![
                q.null(vec![]),
                q.node(&term("typeSpec"), vec![q.atom(":"), ty.clone()]),
            ],
        );
        let opaque = q.node(
            &cmd("opaque"),
            vec![q.atom("opaque"), decl_id, sig, q.null(vec![])],
        );
        q.node(&cmd("declaration"), vec![modifiers, opaque])
    };
    let ns = crate::command::get_scope(m)?.curr_namespace().clone();
    let mut full_id =
        lean_calls::init::prelude::name_append(ns, lean_calls::init::prelude::get_id(id));
    let visibility = crate::log::elab_visibility(
        m,
        match &mods.vis_q {
            Some(v) => LOption::some(v.clone()),
            None => LOption::none(),
        },
        false,
    )?;
    let env = m.with_state(|s| s.env().clone());
    if !lean_calls::lean::elab::decl_modifiers::visibility_is_inferred_public(&env, visibility) {
        let env = m.with_state(|s| s.env().clone());
        full_id = lean_calls::lean::modifiers::mk_private_name(&env, full_id);
    }
    // `id`'s ranges come before `initFn` is elaborated (and `id` itself): otherwise the info
    // context `with_decl_name` creates is incomplete and breaks the call hierarchy.
    crate::log::add_declaration_ranges_for_builtin(
        m,
        full_id.clone(),
        arg(&def_stx, 0),
        arg(&def_stx, 1),
    );
    // `@[no_expose] private $[meta%$meta?]? $[unsafe%$unsafe?]? def initFn : IO $type :=
    // with_decl_name% $(mkIdent fullId) do $doSeq` then `$defStx:command`
    let q = InitQuot::new(m)?;
    let attrs = q.null(vec![q.node(
        &term("attributes"),
        vec![
            q.atom("@["),
            q.null(vec![q.simple_attr(q.ident("no_expose", vec![]), vec![])]),
            q.atom("]"),
        ],
    )]);
    let private = q.null(vec![q.node(&cmd("private"), vec![q.atom("private")])]);
    let meta = q.null(
        mods.meta_q
            .iter()
            .map(|tk| q.token_node(&cmd("meta"), "meta", tk))
            .collect(),
    );
    let unsafe_ = q.null(
        mods.unsafe_q
            .iter()
            .map(|tk| q.token_node(&cmd("unsafe"), "unsafe", tk))
            .collect(),
    );
    let modifiers = q.node(
        &cmd("declModifiers"),
        vec![
            q.null(vec![]),
            attrs,
            private,
            q.null(vec![]),
            meta,
            unsafe_,
            q.null(vec![]),
        ],
    );
    let full_ident = {
        use lean_types::init::prelude::TSyntaxApi as _;
        lean_calls::init::meta::defs::lean_mk_ident(full_id)
            .raw()
            .clone()
    };
    let val = q.node(
        &term("withDeclName"),
        vec![
            q.atom("with_decl_name%"),
            q.null(vec![]),
            full_ident,
            q.do_term(do_seq.clone()),
        ],
    );
    let init_fn = q.node(
        &cmd("declaration"),
        vec![modifiers, q.init_fn_def(ty.clone(), val)],
    );
    let cmds = q.null(vec![init_fn, def_stx]);
    lean_calls::lean::elab::command::elab_command(m, cmds)?;
    Ok(())
}

/// `initialize doSeq` (no name).
fn elab_initialize_unnamed(
    m: &mut lean_types::monad::CommandM<'_>,
    decl_modifiers: &Syntax,
    attr_id: &Syntax,
    do_seq: &Syntax,
) -> core::result::Result<(), lean_types::lean::exception::Exception> {
    let Some(mods) = init_modifiers(decl_modifiers) else {
        return invalid_init_modifiers(m, decl_modifiers);
    };
    if let Some(vis) = &mods.vis_q {
        let msg = lean_calls::lean::message::of_format(
            lean_types::init::data::format::basic::Format::text(lean_obj::LString::new(
                "visibility modifiers have no effect on unnamed initialize blocks",
            )),
        );
        crate::log::log_warning_at(m, vis, msg)?;
    }
    let cmd = |s: &str| name_of(&["Lean", "Parser", "Command", s]);
    let term = |s: &str| name_of(&["Lean", "Parser", "Term", s]);
    // The attributes' elements, `attrId` pushed.
    let mut attrs: Vec<Syntax> = match &mods.attrs_q {
        Some(sep) => sep.iter().step_by(2).cloned().collect(),
        None => Vec::new(),
    };
    {
        let q = InitQuot::new(m)?;
        attrs.push(q.simple_attr(attr_id.clone(), vec![]));
    }
    // `$[$doc?:docComment]? @[no_expose, $[$attrs],*] private $[meta%$meta?]? $[unsafe%$unsafe?]?
    // def initFn : IO Unit := do $doSeq`
    let q = InitQuot::new(m)?;
    let mut elems = vec![
        q.simple_attr(q.ident("no_expose", vec![]), vec![]),
        q.atom(","),
    ];
    elems.extend(
        lean_calls::init::meta::defs::mk_sep_array(
            &LArray::from_vec(attrs),
            lean_calls::init::prelude::mk_atom(lean_obj::LString::new(",")),
        )
        .iter()
        .cloned(),
    );
    let attrs = q.null(vec![q.node(
        &term("attributes"),
        vec![q.atom("@["), q.null(elems), q.atom("]")],
    )]);
    let doc = q.null(mods.doc_q.iter().cloned().collect());
    let private = q.null(vec![q.node(&cmd("private"), vec![q.atom("private")])]);
    let meta = q.null(
        mods.meta_q
            .iter()
            .map(|tk| q.token_node(&cmd("meta"), "meta", tk))
            .collect(),
    );
    let unsafe_ = q.null(
        mods.unsafe_q
            .iter()
            .map(|tk| q.token_node(&cmd("unsafe"), "unsafe", tk))
            .collect(),
    );
    let modifiers = q.node(
        &cmd("declModifiers"),
        vec![
            doc,
            attrs,
            private,
            q.null(vec![]),
            meta,
            unsafe_,
            q.null(vec![]),
        ],
    );
    let unit = {
        use lean_types::init::prelude::{Preresolved, PreresolvedApi as _};
        q.ident(
            "Unit",
            vec![
                Preresolved::decl(name_of(&["Unit"]), lean_types::List::from_vec(vec![])),
                Preresolved::namespace(name_of(&["Unit"])),
            ],
        )
    };
    let decl = q.node(
        &cmd("declaration"),
        vec![modifiers, q.init_fn_def(unit, q.do_term(do_seq.clone()))],
    );
    lean_calls::lean::elab::command::elab_command(m, decl)?;
    Ok(())
}

/// `liftMacroM`'s instances at `CommandElabM` (Lean/Elab/Command.lean): the scope's options,
/// namespace and open declarations; the context's reference, macro scope, quotation context
/// (`quotContext?`, else the main module) and recursion depth; the state's maximum recursion depth
/// and next macro scope.
impl crate::util::MacroLiftM for lean_types::monad::CommandM<'_> {
    fn macro_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        use lean_types::lean::elab::command::StateApi as _;
        self.with_state(|s| s.env().clone())
    }
    fn macro_options(&mut self) -> lean_types::lean::data::options::Options {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        crate::command::get_scope(self)
            .expect("the scope stack is never empty")
            .opts()
            .clone()
    }
    fn macro_curr_namespace(&mut self) -> Name {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        crate::command::get_scope(self)
            .expect("the scope stack is never empty")
            .curr_namespace()
            .clone()
    }
    fn macro_open_decls(&mut self) -> List<lean_types::lean::data::open_decl::OpenDecl> {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        crate::command::get_scope(self)
            .expect("the scope stack is never empty")
            .open_decls()
            .clone()
    }
    fn macro_ref(&mut self) -> Syntax {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().r#ref().clone()
    }
    fn macro_curr_macro_scope(&mut self) -> Nat {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().curr_macro_scope().clone()
    }
    fn macro_quot_context(&mut self) -> Name {
        use lean_types::lean::elab::command::ContextApi as _;
        match self.ctx().quot_context_q().get() {
            Some(n) => n.clone(),
            None => {
                let env = crate::util::MacroLiftM::macro_env(self);
                lean_calls::lean::environment::main_module(&env)
            }
        }
    }
    fn macro_rec_depth(&mut self) -> Nat {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().curr_rec_depth().clone()
    }
    fn macro_max_rec_depth(&mut self) -> Nat {
        use lean_types::lean::elab::command::StateApi as _;
        self.with_state(|s| s.max_rec_depth().clone())
    }
    fn next_macro_scope(&mut self) -> Nat {
        use lean_types::lean::elab::command::StateApi as _;
        self.with_state(|s| s.next_macro_scope().clone())
    }
    fn set_next_macro_scope(&mut self, n: Nat) {
        use lean_types::lean::elab::command::StateApi as _;
        self.state().update(|s| s.with_next_macro_scope(n));
    }
    fn macro_error_at(
        &mut self,
        r: Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> lean_types::lean::exception::Exception {
        use lean_types::lean::elab::command::ContextApi as _;
        // `withRef r (throwError msg)`
        let r = lean_calls::init::prelude::replace_ref(&r, self.ctx().r#ref());
        let ctx = self.ctx().clone().with_ref(r);
        match self.with_ctx(&ctx, |m| crate::command::throw_error::<()>(m, msg)) {
            Err(e) => e,
            Ok(()) => unreachable!("throwError returns no value"),
        }
    }
    fn macro_record_extra_mod_use(
        &mut self,
        decl_name: Name,
    ) -> core::result::Result<(), lean_types::lean::exception::Exception> {
        // `recordExtraModUseFromDecl (isMeta := true) declName`, its environment and trace updates
        // through `liftCoreM`.
        let act = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::CoreFamily>(
            0,
            move |cm, _| {
                crate::error_explanation::core_record_extra_mod_use(cm, decl_name.clone(), 1)
                    .map_err(lean_types::lean::exception::Exception::into_obj)
            },
        );
        crate::command::lift_core_m(self, act.into_obj()).map(|_| ())
    }
    fn macro_trace(
        &mut self,
        cls: Name,
        msg: lean_types::lean::message::MessageData,
    ) -> core::result::Result<(), lean_types::lean::exception::Exception> {
        // `trace cls fun _ => msg`: `addTrace` when `isTracingEnabledFor cls`.
        let opts = crate::util::MacroLiftM::macro_options(self);
        // `getInheritedTraceOptions`: the default, `inheritedTraceOptions.get`.
        let inherited = lean_obj::monad::LeanRef::<
            lean_types::lean_std::data::hash_set::basic::HashSet<Name>,
        >::new(
            lean_calls::lean::util::trace::INHERITED_TRACE_OPTIONS
                .get()
                .clone(),
        )
        .expect("inheritedTraceOptions: an IO.Ref")
        .get();
        if slean_data::util::trace::check_trace_option(&inherited, &opts, cls.clone()) {
            crate::syntax::add_trace_cmd(self, &cls, msg)?;
        }
        Ok(())
    }
}

/// `elabAttr attrInstance` (Lean/Elab/Attributes.lean) at `CommandElabM`, outside the exporting
/// scope: the kind (`toAttributeKind`), the attribute syntax with its macros expanded, and its
/// name; the attribute must exist, and an attribute declared by `initialize` must come from a
/// module loaded with its data (#13599), which is then recorded as a `meta` use.
fn elab_attr_instance(
    m: &mut lean_types::monad::CommandM<'_>,
    attr_instance: &Syntax,
) -> core::result::Result<
    lean_types::lean::elab::attributes::Attribute,
    lean_types::lean::exception::Exception,
> {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::attributes::{AttributeImplApi as _, AttributeImplCoreApi as _};
    use lean_types::lean::elab::attributes::{Attribute, AttributeApi as _};
    use lean_types::lean::environment::{EffectiveImportApi as _, EnvironmentHeaderApi as _};
    let text =
        |s: &str| lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(s));
    crate::mutual_def::with_exporting_cmd(m, false, |m| {
        let kind_stx = arg(attr_instance, 0);
        let to_kind = lean_obj::closure::Closure::from_fn_local(2, move |args| {
            crate::attributes::to_attribute_kind(
                &kind_stx,
                lean_types::init::prelude::Context::cast_ref(&args[0]),
                lean_types::init::prelude::State::from_obj(args[1].clone()),
            )
            .into_obj()
        });
        let attr_kind = lean_types::Boxed::<lean_types::lean::attributes::AttributeKind>::from_obj(
            crate::util::lift_macro_m(m, &to_kind.into_obj())?,
        )
        .get();
        let attr = arg(attr_instance, 1);
        // `expandMacros attr` with its default filter (stopping at `by` blocks).
        let by_tactic = name_of(&["Lean", "Parser", "Term", "byTactic"]);
        let p = lean_obj::closure::Closure::from_fn_local(1, move |args| {
            lean_obj::Obj::boxed(!name_beq(Name::cast_ref(&args[0]), &by_tactic) as usize)
        })
        .into_obj();
        let expand = lean_obj::closure::Closure::from_fn_local(2, move |args| {
            lean_calls::init::meta::defs::expand_macros(
                attr.clone(),
                p.clone(),
                lean_types::init::prelude::Context::from_obj(args[0].clone()),
                lean_types::init::prelude::State::from_obj(args[1].clone()),
            )
            .into_obj()
        });
        let attr = Syntax::from_obj(crate::util::lift_macro_m(m, &expand.into_obj())?);
        let k = kind(&attr);
        let attr_name = if name_beq(&k, &name_of(&["Lean", "Parser", "Attr", "simple"])) {
            lean_calls::init::prelude::erase_macro_scopes(&lean_calls::init::prelude::get_id(&arg(
                &attr, 0,
            )))
        } else {
            match k.view() {
                lean_types::init::prelude::NameView::Str { str: s, .. } => {
                    Name::str(Name::anonymous(), s.clone())
                }
                _ => {
                    return crate::syntax::throw_error_at_cmd(m, &attr, text("Unknown attribute"));
                }
            }
        };
        let env = crate::util::MacroLiftM::macro_env(m);
        let r#impl =
            match lean_calls::lean::attributes::get_attribute_impl(env.clone(), attr_name.clone())
                .view()
            {
                ExceptView::Ok { a0 } => a0.clone(),
                _ => {
                    let msg = [
                        text("Unknown attribute `["),
                        lean_calls::lean::message::of_name(attr_name),
                        text("]`"),
                    ]
                    .into_iter()
                    .reduce(lean_types::lean::message::MessageData::compose)
                    .expect("nonempty");
                    return crate::command::throw_error(m, msg);
                }
            };
        let impl_ref = r#impl.to_attribute_impl_core().r#ref().clone();
        // skip `builtin_initialize` attributes
        if lean_calls::lean::compiler::init_attr::get_regular_init_fn_name_for_q(
            env.clone(),
            impl_ref.clone(),
        )
        .get()
        .is_some()
        {
            if let Some(idx) =
                lean_calls::lean::environment::get_module_idx_for_q(&env, &impl_ref).get()
            {
                let header = lean_calls::lean::environment::header(&env);
                if let Some(module) = idx.to_small().and_then(|i| header.modules().get(i)) {
                    if !module.has_data() {
                        let mod_name = {
                            use lean_types::lean::setup::ImportApi as _;
                            module.to_import().module().clone()
                        };
                        let msg = [
                            text("Cannot use attribute `["),
                            lean_calls::lean::message::of_name(attr_name),
                            text("]`: module `"),
                            lean_calls::lean::message::of_name(mod_name.clone()),
                            text("` is loaded for IR only (reached as a private `meta` dependency). Add an import of `"),
                            lean_calls::lean::message::of_name(mod_name),
                            text("`."),
                        ]
                        .into_iter()
                        .reduce(lean_types::lean::message::MessageData::compose)
                        .expect("nonempty");
                        return crate::command::throw_error(m, msg);
                    }
                }
            }
            crate::util::MacroLiftM::macro_record_extra_mod_use(m, impl_ref)?;
        }
        Ok(Attribute::mk(attr_kind, attr_name, attr))
    })
}

/// `elabAttrs attrInstances` (Lean/Elab/Attributes.lean) at `CommandElabM`: each instance
/// elaborated at its own reference, an error logged (`logException`) and the instance dropped.
fn elab_attrs_cmd(
    m: &mut lean_types::monad::CommandM<'_>,
    attr_instances: &[Syntax],
) -> core::result::Result<
    LArray<lean_types::lean::elab::attributes::Attribute>,
    lean_types::lean::exception::Exception,
> {
    use lean_types::lean::elab::command::ContextApi as _;
    let mut attrs = Vec::new();
    for attr in attr_instances {
        let r = lean_calls::init::prelude::replace_ref(attr, m.ctx().r#ref());
        let ctx = m.ctx().clone().with_ref(r);
        match m.with_ctx(&ctx, |m| elab_attr_instance(m, attr)) {
            Ok(a) => attrs.push(a),
            Err(ex) => crate::command::log_exception(m, ex)?,
        }
    }
    Ok(LArray::from_vec(attrs))
}
