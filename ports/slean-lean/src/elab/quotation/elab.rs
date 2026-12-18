//! Port of Lean v4.35.0's `src/Lean/Elab/Quotation.lean` (Copyright (c) 2019 Microsoft
//! Corporation, Sebastian Ullrich, Apache 2.0): the elaboration of syntax quotations as terms
//! (`stxQuot.expand`) and as `match` patterns (`match_syntax.expand`), and their helpers.
//!
//! The quotations of the Lean implementation itself (`` `(alt_idx $rhs) `` and the like) are
//! built as Lean's compiled code builds them: the reference's source information, the
//! quotation context as module and the current macro scope ([`crate::elab::quot::Quot`]). Safe code
//! over lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::core::{Sum, SumApi as _, SumView};
use lean_types::init::prelude::{
    MacroScopesViewApi as _, Name, NameView, SourceInfo, Syntax, SyntaxView, TSyntax,
};
use lean_types::lean::elab::quotation::{HeadCheck, HeadCheckView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::{HashSetExt as _, TreeMapExt as _};

use crate::elab::quot::{Quot, arg, name, num_args};

type R<T> = Result<T, Exception>;

/// A quotation alternative: its patterns and right-hand side (`Alt`).
pub type Alt = Prod<List<TSyntax>, TSyntax>;

/// `ArrayStxBuilder`: the elements so far, or an array term.
pub type ArrayStxBuilder = Sum<LArray<TSyntax>, TSyntax>;

fn tsyntax(stx: Syntax) -> TSyntax {
    TSyntax::from_obj(stx.into_obj())
}

fn raw(t: &TSyntax) -> Syntax {
    Syntax::from_obj(t.as_obj().clone())
}

fn s(text: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(text))
}

/// The quotation context of a `TermElabM` computation (`MonadQuotation TermElabM`).
pub(crate) fn quot_of(m: &TermM<'_>) -> Quot {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let core_ctx = m.inner().inner().ctx();
    let cold = core_ctx.to_cold();
    Quot::new(
        core_ctx.r#ref(),
        cold.quot_context().clone(),
        cold.curr_macro_scope().clone(),
    )
}

/// `panic msg` at `String` (Lean's panic, its default the empty string).
fn panic_string(msg: LString) -> LString {
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(LString::new("")),
        msg,
    )
}

/// `panic msg` at `SyntaxNodeKind` (Lean's panic, its default the anonymous name).
fn panic_name(msg: LString) -> Name {
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(Name::anonymous()),
        msg,
    )
}

/// `quote elems` for an array of terms (`quoteArray`, `Init/Meta/Defs.lean`, its elements quoted as
/// themselves): `Array.mkArrayN e₁ … eₙ` up to eight, else `List.toArray [e₁, …]`.
fn quote_array(elems: LArray<TSyntax>) -> TSyntax {
    let xs: Vec<Syntax> = elems.iter().map(raw).collect();
    let r = if xs.len() <= 8 {
        let f = Name::str(
            name(&["Array"]),
            LString::new(&format!("mkArray{}", xs.len())),
        );
        slean_init::core_data::init::meta::defs::syntax_mk_c_app(f, LArray::from_vec(xs).into_obj())
    } else {
        slean_init::core_data::init::meta::defs::syntax_mk_c_app(
            name(&["List", "toArray"]),
            LArray::from_vec(vec![quote_list(xs)]).into_obj(),
        )
    };
    tsyntax(Syntax::from_obj(r.into_obj()))
}

fn panic_message(decl: &str, line: u64, col: u64, msg: &str) -> LString {
    slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Elab.Quotation"),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new(msg),
    )
}

/// `getSepFromSplice splice` (private): the separator of an antiquotation splice (its suffix
/// atom without the trailing `*`).
pub fn get_sep_from_splice(splice: &Syntax) -> LString {
    let suffix = crate::data::vocab::syntax::get_antiquot_splice_suffix(splice);
    if let SyntaxView::Atom { val, .. } = suffix.view() {
        let s = val.as_str();
        let cut = s.char_indices().last().map_or(0, |(i, _)| i);
        LString::new(&s[..cut])
    } else {
        panic_string(panic_message(
            "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.getSepFromSplice",
            50,
            4,
            "unreachable code has been reached",
        ))
    }
}

/// `resolveSectionVariable sectionVars id`: the section variable `id` (or a prefix of it, the
/// rest as projections) names, with `id`'s macro scopes.
pub fn resolve_section_variable(section_vars: &Obj, id: Name) -> List<Prod<Name, List<LString>>> {
    let view = slean_init::core_data::init::prelude::extract_macro_scopes(id);
    let vars = TreeMap::<Name, Name>::cast_ref(section_vars);
    let mut cur = view.name().clone();
    let mut projs: Vec<LString> = Vec::new();
    loop {
        let NameView::Str { pre, str: s } = cur.view() else {
            return List::nil();
        };
        let (pre, s) = (pre.clone(), s.clone());
        let id = slean_init::core_data::init::prelude::macro_scopes_view_review(
            view.clone().with_name(cur.clone()),
        );
        if let Some(new_id) = vars.get(slean_rt::containers::name::quick_cmp, &id) {
            let projs = List::from_vec(projs.into_iter().rev().collect());
            return List::from_vec(vec![Prod::new(new_id.clone(), projs)]);
        }
        projs.push(s);
        cur = pre;
    }
}

/// `ArrayStxBuilder.empty`.
pub fn array_stx_builder_empty() -> ArrayStxBuilder {
    Sum::inl(LArray::from_vec(Vec::new()))
}

/// `ArrayStxBuilder.build b`: the array term.
pub fn array_stx_builder_build(b: ArrayStxBuilder) -> TSyntax {
    match b.view() {
        SumView::Inl { val } => quote_array(val.clone()),
        SumView::Inr { val } => val.clone(),
        _ => unreachable!("Sum has two constructors"),
    }
}

/// `ArrayStxBuilder.push b elem`.
pub fn array_stx_builder_push(b: ArrayStxBuilder, elem: Syntax) -> ArrayStxBuilder {
    match b.view() {
        SumView::Inl { val } => {
            let mut v: Vec<TSyntax> = val.iter().cloned().collect();
            v.push(tsyntax(elem));
            Sum::inl(LArray::from_vec(v))
        }
        SumView::Inr { val } => Sum::inr(slean_init::core_data::init::meta::defs::syntax_mk_c_app(
            name(&["Array", "push"]),
            LArray::from_vec(vec![raw(val), elem]).into_obj(),
        )),
        _ => unreachable!("Sum has two constructors"),
    }
}

/// `ArrayStxBuilder.append b arr appendName`.
pub fn array_stx_builder_append(
    b: ArrayStxBuilder,
    arr: Syntax,
    append_name: Name,
) -> ArrayStxBuilder {
    let built = raw(&array_stx_builder_build(b));
    Sum::inr(slean_init::core_data::init::meta::defs::syntax_mk_c_app(
        append_name,
        LArray::from_vec(vec![built, arr]).into_obj(),
    ))
}

/// `tryAddSyntaxNodeKindInfo stx k`: `stx` recorded as the constant `k` (or `Lean.Parser.Category ++ k`,
/// for the builtin categories) when it exists.
pub fn try_add_syntax_node_kind_info(m: &mut TermM<'_>, stx: Syntax, k: Name) -> R<()> {
    use crate::core::rt::CoreOps as _;
    let env = m.inner().inner().env().clone();
    let k = if crate::env::environment::contains(env.clone(), k.clone(), true) {
        k
    } else {
        let k = slean_init::core_data::init::prelude::name_append(
            name(&["Lean", "Parser", "Category"]),
            k,
        );
        if !crate::env::environment::contains(env, k.clone(), true) {
            return Ok(());
        }
        k
    };
    let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(m.inner_mut(), k)?;
    crate::elab::term::term_elab_m::add_term_info_prime(
        m,
        stx,
        c,
        lean_types::Option::none(),
        lean_types::Option::none(),
        Name::anonymous(),
        false,
        false,
    )
    .map(|_| ())
}

/// `addNamedQuotInfo stx k`: the name of a `` `(k| … ) `` quotation recorded as `k`.
pub fn add_named_quot_info(m: &mut TermM<'_>, stx: &Syntax, k: Name) -> R<Name> {
    if num_args(stx) == 3 && slean_init::core_data::init::meta::defs::syntax_is_atom(&arg(stx, 0)) {
        let a = arg(stx, 0);
        let s = crate::data::vocab::syntax::get_atom_val(&a);
        if s.as_str().chars().count() > 3 {
            let l = slean_init::core_data::init::prelude::syntax_get_pos_q(&a, true);
            let r = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(&a, true);
            if let (Some(l), Some(r)) = (l.get(), r.get()) {
                use lean_types::init::prelude::{PosRawApi as _, SourceInfoApi as _};
                let info = SourceInfo::synthetic(
                    lean_types::init::prelude::PosRaw::mk(l.byte_idx().add(&Nat::small(2))),
                    lean_types::init::prelude::PosRaw::mk(r.byte_idx().sub(&Nat::small(1))),
                    true,
                );
                let n = slean_init::core_data::init::meta::defs::syntax_set_info(info, a);
                try_add_syntax_node_kind_info(m, n, k.clone())?;
            }
        }
    }
    Ok(k)
}

/// `withoutExporting x` in `TermElabM`.
fn without_exporting<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use crate::core::rt::CoreOps as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let env = m.inner().inner().env().clone();
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || !old {
        return x(m);
    }
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, false)
    });
    let r = x(m);
    crate::elab::port_util::meta_modify_env(m.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, old)
    });
    r
}

/// `getQuotKind stx`: the syntax kind a quotation builds (its named category or parser recorded
/// in the info tree).
pub fn get_quot_kind(m: &mut TermM<'_>, stx: &Syntax) -> R<Name> {
    use lean_types::lean::parser::extension::ParserResolutionView;
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let is = |parts: &[&str]| kind == name(parts);
    if is(&["Lean", "Parser", "Command", "quot"]) {
        return add_named_quot_info(m, stx, name(&["command"]));
    }
    if is(&["Lean", "Parser", "Term", "quot"]) {
        return add_named_quot_info(m, stx, name(&["term"]));
    }
    if is(&["Lean", "Parser", "Tactic", "quot"]) {
        return add_named_quot_info(m, stx, name(&["tactic"]));
    }
    if is(&["Lean", "Parser", "Tactic", "quotSeq"]) {
        return add_named_quot_info(m, stx, name(&["tactic", "seq"]));
    }
    if let NameView::Str { pre, str: s } = kind.view()
        && s.as_str() == "quot"
    {
        return add_named_quot_info(m, stx, pre.clone());
    }
    if is(&["Lean", "Parser", "Term", "dynamicQuot"]) {
        let id = arg(stx, 1);
        let res = without_exporting(m, |m| crate::elab::syntax::elab_parser_name(m, &id))?;
        return match res.view() {
            ParserResolutionView::Parser { decl, .. } => Ok(decl.clone()),
            ParserResolutionView::Category { cat } => Ok(cat.clone()),
            ParserResolutionView::Alias { .. } => {
                let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                    &slean_init::core_data::init::prelude::syntax_get_id(&id),
                );
                let k = match crate::parser::safe::extension::alias_entries::get_syntax_kind_of_parser_alias_q(
                    &n,
                ) {
                    Ok(k) => k,
                    Err(e) => {
                        use lean_types::init::data::format::basic::{Format, FormatApi as _};
                        use lean_types::lean::core_m::ContextApi as _;
                        let r = m.inner().inner().ctx().r#ref().clone();
                        let msg = crate::data::vocab::message::message_of_format(Format::text(
                            slean_init::system::init::system::io_error::to_string(e),
                        ));
                        return Err(Exception::error(r, msg));
                    }
                };
                match k.get() {
                    Some(k) => Ok(k.clone()),
                    None => Ok(panic_name(panic_message(
                        "Lean.Elab.Term.Quotation.getQuotKind",
                        231,
                        59,
                        "value is none",
                    ))),
                }
            }
            _ => unreachable!("ParserResolution has three constructors"),
        };
    }
    let msg = MessageData::compose(
        s("unexpected quotation kind "),
        crate::data::vocab::message::message_of_name(kind),
    );
    crate::elab::port_util::throw_error(m, msg)
}

fn nat_usize(n: &Nat) -> usize {
    n.to_u64().expect("a pattern arity fits in a machine word") as usize
}

/// `(_)` as `Unhygienic.run` builds it.
fn unhygienic_hole() -> TSyntax {
    let info = SourceInfo::none();
    tsyntax(Syntax::node(
        info.clone(),
        name(&["Lean", "Parser", "Term", "hole"]),
        LArray::from_vec(vec![Syntax::atom(info, LString::new("_"))]),
    ))
}

/// `noOpMatchAdaptPats taken alt` (private): `alt` with holes for the discriminants `taken`
/// introduces.
pub fn no_op_match_adapt_pats(taken: &HeadCheck, alt: Alt) -> Alt {
    let n = match taken.view() {
        HeadCheckView::Shape { arity, .. } => match arity.get() {
            Some(sz) => nat_usize(sz),
            None => return alt,
        },
        HeadCheckView::Slice {
            num_prefix,
            num_suffix,
        } => nat_usize(num_prefix) + 1 + nat_usize(num_suffix),
        _ => return alt,
    };
    let mut pats: Vec<TSyntax> = std::iter::repeat_with(unhygienic_hole).take(n).collect();
    pats.extend(alt.fst().iter().cloned());
    Prod::new(List::from_vec(pats), alt.snd().clone())
}

/// `adaptRhs fn alt` (private): `alt` with `fn` applied to its right-hand side.
pub fn adapt_rhs(m: &mut TermM<'_>, f: &Obj, alt: Alt) -> R<Alt> {
    let f: &lean_obj::closure::Closure = lean_obj::closure::Closure::cast_ref(f);
    let rhs = f
        .call(m, vec![alt.snd().clone().into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(Prod::new(alt.fst().clone(), TSyntax::from_obj(rhs)))
}

/// `hasNoErrorIfUnused stx` (private): `stx` is `no_error_if_unused% _`, possibly under
/// `clear% _; …`.
pub fn has_no_error_if_unused(stx: &Syntax) -> bool {
    let mut stx = stx.clone();
    loop {
        if crate::elab::quot::is_of_kind(
            &stx,
            &name(&["Lean", "Parser", "Term", "noErrorIfUnused"]),
        ) {
            return true;
        }
        if !crate::elab::quot::is_of_kind(&stx, &name(&["Lean", "Parser", "Term", "clear"])) {
            return false;
        }
        stx = arg(&stx, 3);
    }
}

/// `markRhss rhss` (private): every right-hand side tagged with a fresh `alt_idx` (the map from
/// the tags to the indices), and the indices of those marked `no_error_if_unused%`.
pub fn mark_rhss(
    m: &mut TermM<'_>,
    rhss: &LArray<TSyntax>,
) -> R<Prod<Obj, Prod<HashSet<Nat>, LArray<TSyntax>>>> {
    let mut alt_idx_map: TreeMap<Name, Nat> = TreeMap::empty();
    let mut ignore_if_unused: HashSet<Nat> = HashSet::empty();
    let mut rhss_new: Vec<TSyntax> = Vec::new();
    for rhs in rhss.iter() {
        if has_no_error_if_unused(&raw(rhs)) {
            ignore_if_unused = ignore_if_unused.insert(Nat::from_u64(rhss_new.len() as u64));
        }
        let (idx, rhs) = crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, |m| {
            let q = quot_of(m);
            let idx = q.ident("alt_idx");
            let rhs = q.node(
                name(&["Lean", "Parser", "Term", "app"]),
                vec![idx.clone(), q.null(vec![raw(rhs)])],
            );
            (idx, rhs)
        });
        alt_idx_map = alt_idx_map.insert(
            slean_rt::containers::name::quick_cmp,
            slean_init::core_data::init::prelude::syntax_get_id(&idx),
            Nat::from_u64(rhss_new.len() as u64),
        );
        rhss_new.push(tsyntax(rhs));
    }
    Ok(Prod::new(
        alt_idx_map.into_obj(),
        Prod::new(ignore_if_unused, LArray::from_vec(rhss_new)),
    ))
}

/// `findUsedAlts stx altIdxMap` (private): `stx` without the `alt_idx` tags of `altIdxMap`, and
/// the indices of the tags it had.
pub fn find_used_alts(stx: Syntax, alt_idx_map: &Obj) -> (Syntax, HashSet<Nat>) {
    let map = TreeMap::<Name, Nat>::cast_ref(alt_idx_map);
    let mut used: HashSet<Nat> = HashSet::empty();
    let stx = find_used_alts_go(map, stx, &mut used);
    (stx, used)
}

fn find_used_alts_go(map: &TreeMap<Name, Nat>, stx: Syntax, used: &mut HashSet<Nat>) -> Syntax {
    if crate::elab::quot::is_of_kind(&stx, &name(&["Lean", "Parser", "Term", "app"])) {
        let id = arg(&stx, 0);
        if let SyntaxView::Ident { .. } = id.view() {
            let args = arg(&stx, 1);
            if crate::elab::quot::matches_null(&args, 1) {
                let rhs = arg(&args, 0);
                let idv = slean_init::core_data::init::prelude::syntax_get_id(&id);
                if let Some(idx) = map.get(slean_rt::containers::name::quick_cmp, &idv) {
                    *used = std::mem::replace(used, HashSet::empty()).insert(idx.clone());
                    return rhs;
                }
            }
        }
    }
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            let cs: Vec<Syntax> = args
                .iter()
                .map(|c| find_used_alts_go(map, c.clone(), used))
                .collect();
            Syntax::node(info.clone(), kind.clone(), LArray::from_vec(cs))
        }
        _ => stx,
    }
}

/// `logErrorAt ref msg` in `TermElabM`.
fn log_error_at(m: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> R<()> {
    crate::core::rt::log::log_error_at(m, r, msg)
}

/// `checkUnusedAlts stx alts altIdxMap ignoreIfUnused` (private): an error at every alternative
/// `stx` does not use (unless marked), and `stx` without its tags.
pub fn check_unused_alts(
    m: &mut TermM<'_>,
    stx: Syntax,
    alts: &LArray<Syntax>,
    alt_idx_map: &Obj,
    ignore_if_unused: &HashSet<Nat>,
) -> R<Syntax> {
    let (stx, used) = find_used_alts(stx, alt_idx_map);
    for (i, alt) in alts.iter().enumerate() {
        let n = Nat::from_u64(i as u64);
        if !(used.contains(&n) || ignore_if_unused.contains(&n)) {
            let msg = {
                use lean_types::init::data::format::basic::{Format, FormatApi as _};
                let text = format!(
                    "redundant alternative #{}",
                    slean_init::core_data::init::data::repr::nat_repr_fast(Nat::from_u64(
                        i as u64 + 1
                    ))
                    .as_str()
                );
                crate::data::vocab::message::message_of_format(Format::text(LString::new(&text)))
            };
            log_error_at(m, alt, msg)?;
        }
    }
    Ok(stx)
}

/// `elabNoErrorIfUnused stx expectedType?`: `no_error_if_unused% t` elaborates `t`.
pub fn elab_no_error_if_unused(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: lean_types::Option<Expr>,
) -> R<Expr> {
    if !crate::elab::quot::is_of_kind(&stx, &name(&["Lean", "Parser", "Term", "noErrorIfUnused"])) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    crate::elab::term::term_elab_m::elab_term(m, arg(&stx, 1), expected_type_q, true, true)
}

lean_obj::global! {
    /// `Lean.firstFrontendMacroScope`.
    pub static FIRST_FRONTEND_MACRO_SCOPE: Nat = "l_Lean_firstFrontendMacroScope";
}

/// The quotation context of `Unhygienic.run`: no source information, module `UnhygienicMain`,
/// the first frontend macro scope.
pub(crate) fn unhygienic_quot() -> Quot {
    Quot {
        info: SourceInfo::none(),
        main_module: name(&["UnhygienicMain"]),
        scp: FIRST_FRONTEND_MACRO_SCOPE.get().clone(),
    }
}

fn decl(parts: &[&str]) -> lean_types::init::prelude::Preresolved {
    use lean_types::init::prelude::PreresolvedApi as _;
    lean_types::init::prelude::Preresolved::decl(name(parts), List::nil())
}

fn namespace(parts: &[&str]) -> lean_types::init::prelude::Preresolved {
    use lean_types::init::prelude::PreresolvedApi as _;
    lean_types::init::prelude::Preresolved::namespace(name(parts))
}

fn app(q: &Quot, f: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(
        name(&["Lean", "Parser", "Term", "app"]),
        vec![f, q.null(args)],
    )
}

/// `getSepStxFromSplice splice` (private): the separator term of a `sepBy` splice
/// (`mkNullNode` for none, `mkAtom "sep"`), unhygienically.
pub fn get_sep_stx_from_splice(splice: &Syntax) -> Syntax {
    let sep = get_sep_from_splice(splice);
    let q = unhygienic_quot();
    if sep.as_str().is_empty() {
        return q.ident_pre(
            "mkNullNode",
            name(&["mkNullNode"]),
            vec![decl(&["Lean", "mkNullNode"])],
        );
    }
    let f = q.ident_pre("mkAtom", name(&["mkAtom"]), vec![decl(&["Lean", "mkAtom"])]);
    let lit = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_str_lit(sep, SourceInfo::none())
            .into_obj(),
    );
    app(&q, f, vec![lit])
}

/// `mkTuple es`: `Unit.unit`, `e`, or the nested `Prod.mk` of the elements.
pub fn mk_tuple(m: &TermM<'_>, es: &[Syntax]) -> Syntax {
    match es {
        [] => quot_of(m).ident_pre(
            "Unit.unit",
            name(&["Unit", "unit"]),
            vec![decl(&["Unit", "unit"])],
        ),
        [e] => e.clone(),
        [e0, rest @ ..] => {
            let stx = mk_tuple(m, rest);
            let q = quot_of(m);
            let f = q.ident_pre(
                "Prod.mk",
                name(&["Prod", "mk"]),
                vec![decl(&["Prod", "mk"]), namespace(&["Prod", "mk"])],
            );
            app(&q, f, vec![e0.clone(), stx])
        }
    }
}

/// `ArrayStxBuilder.mkNode b k`: the term building the node of kind `k` from the elements
/// (`Syntax.node1` … `Syntax.node8` for up to eight, else `Syntax.node` over the array).
pub fn array_stx_builder_mk_node(m: &TermM<'_>, b: ArrayStxBuilder, k: &Name) -> TSyntax {
    let q = quot_of(m);
    let kq = crate::elab::quot::quote_name(k);
    let info = q.ident("info");
    if let SumView::Inl { val } = b.view()
        && (1..=8).contains(&val.len())
    {
        let n = val.len();
        let node_n = format!("node{n}");
        let f = q.ident_pre(
            &format!("Syntax.{node_n}"),
            name(&["Syntax", &node_n]),
            vec![decl(&["Lean", "Syntax", &node_n])],
        );
        let mut args = vec![info, kq];
        args.extend(val.iter().map(raw));
        return tsyntax(app(&q, f, args));
    }
    let f = q.ident_pre(
        "Syntax.node",
        name(&["Syntax", "node"]),
        vec![
            decl(&["Lean", "Syntax", "node"]),
            namespace(&["Lean", "Syntax", "node"]),
        ],
    );
    let arr = raw(&array_stx_builder_build(b));
    tsyntax(app(&q, f, vec![info, kq, arr]))
}

lean_obj::import! {
    /// `match_syntax.expand` as a `TermElabM` macro (`adaptExpander`'s argument).
    pap fn match_syntax_expand_pap() -> lean_obj::closure::Closure =
        "l_Lean_Elab_Term_Quotation_match__syntax_expand___boxed" / 8;
}

/// `elabMatchSyntax`: `adaptExpander match_syntax.expand`.
pub fn elab_match_syntax(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: lean_types::Option<Expr>,
) -> R<Expr> {
    crate::elab::term::term_elab_m::adapt_expander(
        m,
        match_syntax_expand_pap().into_obj(),
        stx,
        expected_type_q,
    )
}

/// Port entries of `Lean.Elab.Quotation`.
pub mod entries {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.getSepFromSplice",
        boxed
    )]
    pub fn get_sep_from_splice(splice: &Syntax) -> LString {
        super::get_sep_from_splice(splice)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.getSepStxFromSplice",
        boxed
    )]
    pub fn get_sep_stx_from_splice(splice: &Syntax) -> Syntax {
        super::get_sep_stx_from_splice(splice)
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.mkTuple", boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
    pub fn mk_tuple(m: &mut TermM<'_>, es: LArray<Syntax>) -> R<Syntax> {
        let es: Vec<Syntax> = es.iter().cloned().collect();
        Ok(super::mk_tuple(m, &es))
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.resolveSectionVariable", boxed)]
    pub fn resolve_section_variable(
        section_vars: &Obj,
        id: Name,
    ) -> List<Prod<Name, List<LString>>> {
        super::resolve_section_variable(section_vars, id)
    }
    /// `resolveSectionVariable.loop`: from `id` (with `projs` already split off) up.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.resolveSectionVariable.loop",
        boxed
    )]
    pub fn resolve_section_variable_loop(
        section_vars: &Obj,
        extraction_result: &lean_types::init::prelude::MacroScopesView,
        id: Name,
        projs: List<LString>,
    ) -> List<Prod<Name, List<LString>>> {
        let vars = TreeMap::<Name, Name>::cast_ref(section_vars);
        let mut cur = id;
        let mut projs: Vec<LString> = projs.iter().cloned().collect();
        loop {
            let NameView::Str { pre, str: s } = cur.view() else {
                return List::nil();
            };
            let (pre, s) = (pre.clone(), s.clone());
            let id = slean_init::core_data::init::prelude::macro_scopes_view_review(
                extraction_result.clone().with_name(cur.clone()),
            );
            if let Some(new_id) = vars.get(slean_rt::containers::name::quick_cmp, &id) {
                return List::from_vec(vec![Prod::new(new_id.clone(), List::from_vec(projs))]);
            }
            projs.insert(0, s);
            cur = pre;
        }
    }
    #[lean_obj::lean_export(
        "Lean.Elab.Term.Quotation.ArrayStxBuilder.empty",
        module = "Lean.Elab.Quotation"
    )]
    pub fn array_stx_builder_empty() -> ArrayStxBuilder {
        super::array_stx_builder_empty()
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.ArrayStxBuilder.build")]
    pub fn array_stx_builder_build(b: ArrayStxBuilder) -> TSyntax {
        super::array_stx_builder_build(b)
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.ArrayStxBuilder.push")]
    pub fn array_stx_builder_push(b: ArrayStxBuilder, elem: Syntax) -> ArrayStxBuilder {
        super::array_stx_builder_push(b, elem)
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.ArrayStxBuilder.append")]
    pub fn array_stx_builder_append(
        b: ArrayStxBuilder,
        arr: Syntax,
        append_name: Name,
    ) -> ArrayStxBuilder {
        super::array_stx_builder_append(b, arr, append_name)
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.ArrayStxBuilder.mkNode", boxed, red_arg(x0, x1, x6 borrowed, void), red_arg_boxed)]
    pub fn array_stx_builder_mk_node(m: &mut TermM<'_>, b: ArrayStxBuilder, k: Name) -> R<TSyntax> {
        Ok(super::array_stx_builder_mk_node(m, b, &k))
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.tryAddSyntaxNodeKindInfo", boxed)]
    pub fn try_add_syntax_node_kind_info(m: &mut TermM<'_>, stx: Syntax, k: Name) -> R<()> {
        super::try_add_syntax_node_kind_info(m, stx, k)
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.addNamedQuotInfo", boxed)]
    pub fn add_named_quot_info(m: &mut TermM<'_>, stx: &Syntax, k: Name) -> R<Name> {
        super::add_named_quot_info(m, stx, k)
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.getQuotKind", boxed)]
    pub fn get_quot_kind(m: &mut TermM<'_>, stx: Syntax) -> R<Name> {
        super::get_quot_kind(m, &stx)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.noOpMatchAdaptPats"
    )]
    pub fn no_op_match_adapt_pats(taken: HeadCheck, alt: Alt) -> Alt {
        super::no_op_match_adapt_pats(&taken, alt)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.adaptRhs",
        boxed
    )]
    pub fn adapt_rhs(m: &mut TermM<'_>, f: Obj, alt: Alt) -> R<Alt> {
        super::adapt_rhs(m, &f, alt)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.hasNoErrorIfUnused",
        boxed
    )]
    pub fn has_no_error_if_unused(stx: Syntax) -> bool {
        super::has_no_error_if_unused(&stx)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.markRhss",
        boxed
    )]
    pub fn mark_rhss(
        m: &mut TermM<'_>,
        rhss: &LArray<TSyntax>,
    ) -> R<Prod<Obj, Prod<HashSet<Nat>, LArray<TSyntax>>>> {
        super::mark_rhss(m, rhss)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.findUsedAlts",
        boxed
    )]
    pub fn find_used_alts(
        _m: &mut TermM<'_>,
        stx: Syntax,
        alt_idx_map: &Obj,
    ) -> R<Prod<Syntax, HashSet<Nat>>> {
        let (stx, used) = super::find_used_alts(stx, alt_idx_map);
        Ok(Prod::new(stx, used))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.checkUnusedAlts",
        boxed
    )]
    pub fn check_unused_alts(
        m: &mut TermM<'_>,
        stx: Syntax,
        alts: &LArray<Syntax>,
        alt_idx_map: &Obj,
        ignore_if_unused: &HashSet<Nat>,
    ) -> R<Syntax> {
        super::check_unused_alts(m, stx, alts, alt_idx_map, ignore_if_unused)
    }
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.match",
        decl = "Lean.Elab.Term.Quotation.elabMatchSyntax",
        lean_src = "Lean/Elab/Quotation.lean:681",
        range = "681:29-682:35",
        selection = "681:33-681:48"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.elabMatchSyntax", boxed)]
    pub fn elab_match_syntax(
        m: &mut TermM<'_>,
        stx: Syntax,
        expected_type_q: lean_types::Option<Expr>,
    ) -> R<Expr> {
        super::elab_match_syntax(m, stx, expected_type_q)
    }
    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Term.noErrorIfUnused",
        decl = "Lean.Elab.Term.Quotation.elabNoErrorIfUnused",
        lean_src = "Lean/Elab/Quotation.lean:684",
        range = "684:37-687:31",
        selection = "684:41-684:60"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.elabNoErrorIfUnused", boxed)]
    pub fn elab_no_error_if_unused(
        m: &mut TermM<'_>,
        stx: Syntax,
        expected_type_q: lean_types::Option<Expr>,
    ) -> R<Expr> {
        super::elab_no_error_if_unused(m, stx, expected_type_q)
    }
}

/// The namespaces open at this module's quotations (their `hygieneInfo` preresolved names):
/// `Lean.Elab.Term.Quotation` and the `open`s of `Quotation.lean`, innermost first.
const OPEN: &[&[&str]] = &[
    &["Lean", "Elab", "Term", "Quotation"],
    &["Lean", "TSyntax", "Compat"],
    &["Lean", "Meta"],
    &["Lean", "Syntax"],
    &["Lean", "Parser", "Term"],
];

fn term_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

/// `fun x => body` quoted.
fn quoted_fun1(q: &Quot, x: Syntax, body: Syntax) -> Syntax {
    q.node(
        term_kind("fun"),
        vec![
            q.atom("fun"),
            q.node(
                term_kind("basicFun"),
                vec![q.null(vec![x]), q.null(Vec::new()), q.atom("=>"), body],
            ),
        ],
    )
}

/// `mkSyntaxQuotation stx kind`: the term binding the reference's source information, the macro
/// scope and the quotation context once, then building `stx` (of kind `kind`).
pub fn mk_syntax_quotation(m: &TermM<'_>, stx: Syntax, kind: &Name) -> Syntax {
    let q = quot_of(m);
    let bind = || {
        q.ident_pre(
            "Bind.bind",
            name(&["Bind", "bind"]),
            vec![decl(&["Bind", "bind"])],
        )
    };
    let paren = |t: Syntax| q.paren(OPEN, t);
    let mk = q.node(
        term_kind("explicit"),
        vec![
            q.atom("@"),
            q.ident_pre(
                "TSyntax.mk",
                name(&["TSyntax", "mk"]),
                vec![
                    decl(&["Lean", "TSyntax", "mk"]),
                    namespace(&["Lean", "TSyntax", "mk"]),
                ],
            ),
        ],
    );
    let pure = q.ident_pre(
        "Pure.pure",
        name(&["Pure", "pure"]),
        vec![decl(&["Pure", "pure"])],
    );
    let inner = app(
        &q,
        pure,
        vec![paren(app(
            &q,
            mk,
            vec![crate::elab::quot::quote_name(kind), stx],
        ))],
    );
    let get_context = q.ident_pre(
        "MonadQuotation.getContext",
        name(&["MonadQuotation", "getContext"]),
        vec![decl(&["Lean", "MonadQuotation", "getContext"])],
    );
    let l3 = quoted_fun1(&q, q.ident("quotCtx"), inner);
    let a3 = app(&q, bind(), vec![get_context, paren(l3)]);
    let get_scope = q.ident_pre(
        "getCurrMacroScope",
        name(&["getCurrMacroScope"]),
        vec![decl(&["Lean", "MonadQuotation", "getCurrMacroScope"])],
    );
    let l2 = quoted_fun1(&q, q.ident("scp"), a3);
    let a2 = app(&q, bind(), vec![get_scope, paren(l2)]);
    let mk_info = q.ident_pre(
        "MonadRef.mkInfoFromRefPos",
        name(&["MonadRef", "mkInfoFromRefPos"]),
        vec![decl(&["Lean", "MonadRef", "mkInfoFromRefPos"])],
    );
    let l1 = quoted_fun1(&q, q.ident("info"), a2);
    app(&q, bind(), vec![mk_info, paren(l1)])
}

/// `stxQuot.expand stx`: a syntax quotation as the term building its syntax.
pub fn stx_quot_expand(m: &mut TermM<'_>, stx: &Syntax) -> R<Syntax> {
    let stx = if num_args(stx) == 1 {
        arg(stx, 0)
    } else {
        stx.clone()
    };
    let kind = get_quot_kind(m, &stx)?;
    let content = crate::data::vocab::syntax::get_quot_content(stx);
    let quoted = quote_syntax(m, &content)?;
    Ok(mk_syntax_quotation(m, quoted, &kind))
}

lean_obj::import! {
    /// `ResolveName.resolveGlobalName env opts ns openDecls id`.
    fn resolve_global_name_in(env: lean_types::lean::environment::LeanEnvironment, opts: &lean_types::lean::data::options::Options, ns: Name, open_decls: List<lean_types::lean::data::open_decl::OpenDecl>, id: Name) -> List<Prod<Name, List<LString>>> =
        "l_Lean_ResolveName_resolveGlobalName"(env, opts, ns, open_decls, id);
    /// `ResolveName.resolveNamespace env ns openDecls id`.
    fn resolve_namespace_in(env: lean_types::lean::environment::LeanEnvironment, ns: Name, open_decls: List<lean_types::lean::data::open_decl::OpenDecl>, id: Name) -> List<Name> =
        "l_Lean_ResolveName_resolveNamespace"(env, ns, open_decls, id);
}

/// `resolveGlobalName id enableLog` in `TermElabM` (`Lean/ResolveName.lean`): the interpretations
/// of `id` here, with `checkPrivateInPublic`'s warning for a private one reached from a public
/// scope.
fn resolve_global_name(
    m: &mut TermM<'_>,
    id: Name,
    enable_log: bool,
) -> R<List<Prod<Name, List<LString>>>> {
    use crate::core::rt::CoreOps as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let env = m.inner().inner().env().clone();
    let cold = m.inner().inner().ctx().to_cold().clone();
    let res = resolve_global_name_in(
        env.clone(),
        cold.options(),
        cold.curr_namespace().clone(),
        cold.open_decls().clone(),
        id,
    );
    if enable_log
        && env.is_exporting()
        && let Some(prv) = res
            .iter()
            .find(|p| crate::core::private_name::is_private_name(p.fst()))
    {
        check_private_in_public(m, &env, cold.options(), &prv.fst().clone())?;
    }
    Ok(res)
}

/// `checkPrivateInPublic id`: a warning when a private declaration is reached from a public scope
/// (allowed under `backward.privateInPublic`).
fn check_private_in_public(
    m: &mut TermM<'_>,
    env: &lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    id: &Name,
) -> R<()> {
    use lean_types::lean::data::options::OptionApi as _;
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let o = crate::lean_globals::lean::resolve_name::WARN.get();
    if env.is_exporting()
        && crate::core::private_name::is_private_name(id)
        && crate::data::data::options::option_get_bool(
            opts.clone(),
            o.name().clone(),
            o.def_value().get(),
        )
    {
        let msg = MessageData::compose(
            MessageData::compose(
                s("Private declaration `"),
                crate::data::vocab::message_format::of_const_name_port(id.clone(), false),
            ),
            s(
                "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning.",
            ),
        );
        crate::core::rt::log::log(
            m,
            msg,
            lean_types::lean::message::MessageSeverity::Warning,
            false,
        )?;
    }
    Ok(())
}

/// `resolveNamespaceCore id (allowEmpty := true)` in `TermElabM`: the namespaces `id` may name here
/// (none is no error).
fn resolve_namespace_core(m: &mut TermM<'_>, id: Name) -> R<List<Name>> {
    use crate::core::rt::CoreOps as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let env = m.inner().inner().env().clone();
    let cold = m.inner().inner().ctx().to_cold().clone();
    Ok(resolve_namespace_in(
        env,
        cold.curr_namespace().clone(),
        cold.open_decls().clone(),
        id,
    ))
}

/// `quote (s : Substring.Raw)`: `String.toRawSubstring' "s"`.
fn quote_substring(s: &lean_types::init::prelude::SubstringRaw) -> Syntax {
    use lean_types::init::prelude::SubstringRawApi as _;
    let text = slean_rt::string::utf8_extract(
        s.str(),
        ::lean_obj::retype_ref(s.start_pos()),
        ::lean_obj::retype_ref(s.stop_pos()),
    );
    let lit = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_str_lit(text, SourceInfo::none())
            .into_obj(),
    );
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_c_app(
            name(&["String", "toRawSubstring'"]),
            LArray::from_vec(vec![lit]).into_obj(),
        )
        .into_obj(),
    )
}

/// `quote (s : String)`: the string literal.
fn quote_string(s: &LString) -> Syntax {
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_str_lit(s.clone(), SourceInfo::none())
            .into_obj(),
    )
}

/// `mkAtom ","`, the separator `mkSepArray` puts between the quoted elements of a list.
fn comma() -> Syntax {
    Syntax::atom(SourceInfo::none(), LString::new(","))
}

/// `mkSepArray as sep`.
fn sep_array(xs: Vec<Syntax>, sep: Syntax) -> Vec<Syntax> {
    let mut out = Vec::new();
    for (i, x) in xs.into_iter().enumerate() {
        if i > 0 {
            out.push(sep.clone());
        }
        out.push(x);
    }
    out
}

/// `floatOutAntiquotTerms stx` (private): every antiquotation of `stx` whose term is not an
/// atomic identifier replaced by a fresh `__stx_lift` identifier; the last one replaced (its
/// identifier and term) is the `let` the caller wraps around its result (the state's
/// `modify (fun _ stx => …)` keeps only that one).
pub fn float_out_antiquot_terms(
    m: &mut TermM<'_>,
    stx: Syntax,
    last: &mut Option<(Syntax, Syntax)>,
) -> R<Syntax> {
    let syn = crate::data::vocab::syntax::is_antiquots(stx.clone())
        && !crate::data::vocab::syntax::is_escaped_antiquot(
            &crate::data::vocab::syntax::get_canonical_antiquot(stx.clone()),
        );
    if syn {
        let e = crate::data::vocab::syntax::get_antiquot_term(
            &crate::data::vocab::syntax::get_canonical_antiquot(stx.clone()),
        );
        let atomic_ident = matches!(e.view(), SyntaxView::Ident { .. })
            && crate::data::data::name::is_atomic(
                &slean_init::core_data::init::prelude::syntax_get_id(&e),
            );
        if atomic_ident {
            return Ok(stx);
        }
        let a = crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, |m| {
            quot_of(m).ident("__stx_lift")
        });
        *last = Some((a.clone(), e));
        let stx = if crate::elab::quot::is_of_kind(&stx, &name(&["choice"])) {
            let args: Vec<Syntax> = crate::elab::quot::args(&stx)
                .into_iter()
                .map(|s| crate::elab::quot::set_arg(s, 2, a.clone()))
                .collect();
            Syntax::node(
                SourceInfo::none(),
                crate::elab::quot::null_kind(),
                LArray::from_vec(args),
            )
        } else {
            crate::elab::quot::set_arg(stx, 2, a)
        };
        return Ok(stx);
    }
    match stx.view() {
        SyntaxView::Node { info, kind, args } => {
            let (info, kind) = (info.clone(), kind.clone());
            let args: Vec<Syntax> = args.iter().cloned().collect();
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(float_out_antiquot_terms(m, a, last)?);
            }
            Ok(Syntax::node(info, kind, LArray::from_vec(out)))
        }
        _ => Ok(stx),
    }
}

/// The `let` a floated antiquotation term binds around `stx` (`bindLets stx`).
fn bind_lets(m: &TermM<'_>, last: &Option<(Syntax, Syntax)>, stx: Syntax) -> Syntax {
    let Some((a, e)) = last else {
        return stx;
    };
    let q = quot_of(m);
    q.node(
        term_kind("let"),
        vec![
            q.atom("let"),
            q.node(term_kind("letConfig"), vec![q.null(Vec::new())]),
            q.node(
                term_kind("letDecl"),
                vec![q.node(
                    term_kind("letIdDecl"),
                    vec![
                        q.node(term_kind("letId"), vec![a.clone()]),
                        q.null(Vec::new()),
                        q.null(Vec::new()),
                        q.atom(":="),
                        e.clone(),
                    ],
                )],
            ),
            q.atom(";"),
            stx,
        ],
    )
}

fn explicit_ident(
    q: &Quot,
    raw: &str,
    val: &[&str],
    pre: Vec<lean_types::init::prelude::Preresolved>,
) -> Syntax {
    q.node(
        term_kind("explicit"),
        vec![q.atom("@"), q.ident_pre(raw, name(val), pre)],
    )
}

/// `quoteSyntax stx` (private): the term building `stx` at the quotation's run time (its
/// identifiers with the global scopes resolved now, its antiquotations inserted, its splices
/// expanded).
pub fn quote_syntax(m: &mut TermM<'_>, stx: &Syntax) -> R<Syntax> {
    match stx.view() {
        SyntaxView::Ident {
            raw_val,
            val,
            preresolved,
            ..
        } => {
            let (raw_val, val, preresolved) = (raw_val.clone(), val.clone(), preresolved.clone());
            let opts = crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
            let hygiene = crate::core::rt::options::get_bool(&opts, &name(&["hygiene"]), true);
            let q = quot_of(m);
            let syntax_ident = || {
                q.ident_pre(
                    "Syntax.ident",
                    name(&["Syntax", "ident"]),
                    vec![
                        decl(&["Lean", "Syntax", "ident"]),
                        namespace(&["Lean", "Syntax", "ident"]),
                    ],
                )
            };
            if !hygiene {
                return Ok(app(
                    &q,
                    syntax_ident(),
                    vec![
                        q.ident("info"),
                        quote_substring(&raw_val),
                        crate::elab::quot::quote_name(&val),
                        quote_preresolved_list(preresolved),
                    ],
                ));
            }
            let consts = resolve_global_name(m, val.clone(), true)?;
            let section_vars = {
                use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
                resolve_section_variable(m.ctx().section_vars(), val.clone())
            };
            let namespaces = resolve_namespace_core(m, val.clone())?;
            let mut pre: Vec<lean_types::init::prelude::Preresolved> = Vec::new();
            for p in consts.iter().chain(section_vars.iter()) {
                use lean_types::init::prelude::PreresolvedApi as _;
                pre.push(lean_types::init::prelude::Preresolved::decl(
                    p.fst().clone(),
                    p.snd().clone(),
                ));
            }
            for ns in namespaces.iter() {
                use lean_types::init::prelude::PreresolvedApi as _;
                pre.push(lean_types::init::prelude::Preresolved::namespace(
                    ns.clone(),
                ));
            }
            pre.extend(preresolved.iter().cloned());
            let q = quot_of(m);
            let add_scope = q.paren(
                OPEN,
                app(
                    &q,
                    q.ident_pre(
                        "addMacroScope",
                        name(&["addMacroScope"]),
                        vec![decl(&["Lean", "addMacroScope"])],
                    ),
                    vec![
                        q.ident("quotCtx"),
                        crate::elab::quot::quote_name(&val),
                        q.ident("scp"),
                    ],
                ),
            );
            Ok(app(
                &q,
                syntax_ident(),
                vec![
                    q.ident("info"),
                    quote_substring(&raw_val),
                    add_scope,
                    quote_preresolved_list(List::from_vec(pre)),
                ],
            ))
        }
        SyntaxView::Node { kind, .. } => {
            let k = kind.clone();
            if let Some(p) = crate::data::vocab::syntax::antiquot_kind_q(stx).get() {
                if let Some(n) = super::util::get_antiquot_kind_spec_q(stx).get() {
                    try_add_syntax_node_kind_info(m, n.clone(), p.fst().clone())?;
                }
            }
            let canonical = crate::data::vocab::syntax::get_canonical_antiquot(stx.clone());
            if crate::data::vocab::syntax::is_antiquots(stx.clone())
                && !crate::data::vocab::syntax::is_escaped_antiquot(&canonical)
            {
                let ks: Vec<Name> = crate::data::vocab::syntax::antiquot_kinds(stx.clone())
                    .iter()
                    .map(|p| p.fst().clone())
                    .collect();
                let q = quot_of(m);
                let raw_f = explicit_ident(
                    &q,
                    "TSyntax.raw",
                    &["TSyntax", "raw"],
                    vec![decl(&["Lean", "TSyntax", "raw"])],
                );
                return Ok(app(
                    &q,
                    raw_f,
                    vec![
                        quote_name_list(List::from_vec(ks)),
                        crate::data::vocab::syntax::get_antiquot_term(&canonical),
                    ],
                ));
            }
            if crate::data::vocab::syntax::is_token_antiquot(stx.clone())
                && !crate::data::vocab::syntax::is_escaped_antiquot(stx)
            {
                let tok = arg(stx, 0);
                let SyntaxView::Atom { val, .. } = tok.view() else {
                    return crate::elab::port_util::throw_error_at(m, stx, s("expected token"));
                };
                let val = val.clone();
                let q = quot_of(m);
                let from_ref = app(
                    &q,
                    q.ident_pre(
                        "SourceInfo.fromRef",
                        name(&["SourceInfo", "fromRef"]),
                        vec![
                            decl(&["Lean", "SourceInfo", "fromRef"]),
                            namespace(&["Lean", "SourceInfo", "fromRef"]),
                        ],
                    ),
                    vec![
                        crate::data::vocab::syntax::get_antiquot_term(stx),
                        q.node(
                            term_kind("namedArgument"),
                            vec![
                                q.atom("("),
                                q.ident("canonical"),
                                q.atom(":="),
                                q.ident_pre("true", name(&["true"]), vec![decl(&["Bool", "true"])]),
                                q.atom(")"),
                            ],
                        ),
                    ],
                );
                let atom_f = q.ident_pre(
                    "Syntax.atom",
                    name(&["Syntax", "atom"]),
                    vec![
                        decl(&["Lean", "Syntax", "atom"]),
                        namespace(&["Lean", "Syntax", "atom"]),
                    ],
                );
                return Ok(app(
                    &q,
                    atom_f,
                    vec![q.paren(OPEN, from_ref), quote_string(&val)],
                ));
            }
            if crate::data::vocab::syntax::is_antiquot_suffix_splice(stx)
                && !crate::data::vocab::syntax::is_escaped_antiquot(
                    &crate::data::vocab::syntax::get_canonical_antiquot(
                        crate::data::vocab::syntax::get_antiquot_suffix_splice_inner(stx),
                    ),
                )
            {
                return crate::elab::port_util::throw_error_at(
                    m,
                    stx,
                    s("unexpected antiquotation splice"),
                );
            }
            if crate::data::vocab::syntax::is_antiquot_splice(stx)
                && !crate::data::vocab::syntax::is_escaped_antiquot(stx)
            {
                return crate::elab::port_util::throw_error_at(
                    m,
                    stx,
                    s("unexpected antiquotation splice"),
                );
            }
            let stx = crate::data::vocab::syntax::unescape_antiquot(stx.clone());
            let mut args = array_stx_builder_empty();
            let env = {
                use crate::core::rt::CoreOps as _;
                m.inner().inner().env().clone()
            };
            let append_name =
                if crate::env::environment::contains(env, name(&["Array", "append"]), true) {
                    name(&["Array", "append"])
                } else {
                    name(&["Array", "appendCore"])
                };
            let is_null = k == crate::elab::quot::null_kind();
            for a in crate::elab::quot::args(&stx) {
                if is_null
                    && crate::data::vocab::syntax::is_antiquot_suffix_splice(&a)
                    && !crate::data::vocab::syntax::is_escaped_antiquot(
                        &crate::data::vocab::syntax::get_canonical_antiquot(
                            crate::data::vocab::syntax::get_antiquot_suffix_splice_inner(&a),
                        ),
                    )
                {
                    let antiquot = crate::data::vocab::syntax::get_antiquot_suffix_splice_inner(&a);
                    let ks: Vec<Name> =
                        crate::data::vocab::syntax::antiquot_kinds(antiquot.clone())
                            .iter()
                            .map(|p| p.fst().clone())
                            .collect();
                    let val = crate::data::vocab::syntax::get_antiquot_term(
                        &crate::data::vocab::syntax::get_canonical_antiquot(antiquot),
                    );
                    let ksq = || quote_name_list(List::from_vec(ks.clone()));
                    let kind = crate::data::vocab::syntax::antiquot_suffix_splice_q(&a);
                    let simple = kind.get().and_then(|n| match n.view() {
                        NameView::Str { pre, str: s } if *pre == Name::anonymous() => {
                            Some(s.as_str().to_string())
                        }
                        _ => None,
                    });
                    let q = quot_of(m);
                    let spliced = match simple.as_deref() {
                        Some("optional") => {
                            let raw_f = explicit_ident(
                                &q,
                                "TSyntax.raw",
                                &["TSyntax", "raw"],
                                vec![decl(&["Lean", "TSyntax", "raw"])],
                            );
                            let mapped = app(
                                &q,
                                q.ident_pre(
                                    "Option.map",
                                    name(&["Option", "map"]),
                                    vec![decl(&["Option", "map"])],
                                ),
                                vec![q.paren(OPEN, app(&q, raw_f, vec![ksq()])), val],
                            );
                            let x = || q.ident("x");
                            let some_x = app(
                                &q,
                                q.ident_pre(
                                    "some",
                                    name(&["some"]),
                                    vec![decl(&["Option", "some"])],
                                ),
                                vec![x()],
                            );
                            let push = app(
                                &q,
                                q.ident_pre(
                                    "Array.empty.push",
                                    name(&["Array", "empty", "push"]),
                                    vec![{
                                        use lean_types::init::prelude::PreresolvedApi as _;
                                        lean_types::init::prelude::Preresolved::decl(
                                            name(&["Array", "empty"]),
                                            List::from_vec(vec![LString::new("push")]),
                                        )
                                    }],
                                ),
                                vec![x()],
                            );
                            let none = q.ident_pre(
                                "none",
                                name(&["none"]),
                                vec![decl(&["Option", "none"])],
                            );
                            let empty = q.ident_pre(
                                "Array.empty",
                                name(&["Array", "empty"]),
                                vec![decl(&["Array", "empty"])],
                            );
                            quoted_match(
                                &q,
                                vec![mapped],
                                vec![(vec![some_x], push), (vec![none], empty)],
                            )
                        }
                        Some("many") => {
                            let f = explicit_ident(
                                &q,
                                "TSyntaxArray.raw",
                                &["TSyntaxArray", "raw"],
                                vec![decl(&["Lean", "TSyntaxArray", "raw"])],
                            );
                            app(&q, f, vec![ksq(), val])
                        }
                        Some("sepBy") => {
                            let sep = quote_string(&get_sep_from_splice(&a));
                            let f = explicit_ident(
                                &q,
                                "TSepArray.elemsAndSeps",
                                &["TSepArray", "elemsAndSeps"],
                                vec![decl(&["Lean", "Syntax", "TSepArray", "elemsAndSeps"])],
                            );
                            app(&q, f, vec![ksq(), sep, val])
                        }
                        _ => {
                            let k = kind.get().cloned().unwrap_or_else(Name::anonymous);
                            let msg = MessageData::compose(
                                MessageData::compose(
                                    s("invalid antiquotation suffix splice kind `"),
                                    crate::data::vocab::message::message_of_name(k),
                                ),
                                s("`"),
                            );
                            return crate::elab::port_util::throw_error_at(m, &a, msg);
                        }
                    };
                    args = array_stx_builder_append(args, spliced, append_name.clone());
                } else if is_null
                    && crate::data::vocab::syntax::is_antiquot_splice(&a)
                    && !crate::data::vocab::syntax::is_escaped_antiquot(&a)
                {
                    let kind = crate::data::vocab::syntax::antiquot_splice_kind_q(&a);
                    let is_kind = |s0: &str| kind.get().is_some_and(|n| *n == name(&[s0]));
                    let mut last = None;
                    let a2 = float_out_antiquot_terms(m, a.clone(), &mut last)?;
                    let mut inner: Vec<Syntax> = Vec::new();
                    for c in crate::data::vocab::syntax::get_antiquot_splice_contents(&a2).iter() {
                        inner.push(quote_syntax(m, c)?);
                    }
                    let ids: Vec<Syntax> = super::util::get_antiquotation_ids(m, a2.clone())?
                        .iter()
                        .map(raw)
                        .collect();
                    if ids.is_empty() {
                        return crate::elab::port_util::throw_error_at(
                            m,
                            &stx,
                            s("antiquotation splice must contain at least one antiquotation"),
                        );
                    }
                    let arr = if is_kind("optional") {
                        let q = quot_of(m);
                        let somes: Vec<Syntax> = ids
                            .iter()
                            .map(|id| {
                                app(
                                    &q,
                                    q.ident_pre(
                                        "some",
                                        name(&["some"]),
                                        vec![decl(&["Option", "some"])],
                                    ),
                                    vec![id.clone()],
                                )
                            })
                            .collect();
                        let holes: Vec<Syntax> = ids
                            .iter()
                            .map(|id| {
                                q.node(
                                    term_kind("hole"),
                                    vec![Syntax::atom(
                                        slean_init::core_data::init::prelude::source_info_from_ref(
                                            id, true,
                                        ),
                                        LString::new("_"),
                                    )],
                                )
                            })
                            .collect();
                        let inner_arr = raw(&quote_array(LArray::from_vec(
                            inner.iter().cloned().map(tsyntax).collect(),
                        )));
                        let empty = q.ident_pre(
                            "Array.empty",
                            name(&["Array", "empty"]),
                            vec![decl(&["Array", "empty"])],
                        );
                        quoted_match(&q, ids.clone(), vec![(somes, inner_arr), (holes, empty)])
                    } else {
                        let back = ids.last().cloned().expect("ids is not empty");
                        let mut arr = back;
                        for id in ids[..ids.len() - 1].iter().rev() {
                            let q = quot_of(m);
                            arr = app(
                                &q,
                                q.ident_pre(
                                    "Array.zip",
                                    name(&["Array", "zip"]),
                                    vec![decl(&["Array", "zip"])],
                                ),
                                vec![id.clone(), arr],
                            );
                        }
                        let tuple = mk_tuple(m, &ids);
                        // `inner[0]!`: `lean_array_get`'s out-of-bounds panic, then `default`.
                        let first = inner.first().cloned().unwrap_or_else(|| {
                            lean_types::externs::init::prelude::panic_core(
                                &lean_types::init::prelude::Inhabited::mk(Syntax::missing()),
                                LString::new("Error: index out of bounds"),
                            )
                        });
                        let q = quot_of(m);
                        app(
                            &q,
                            q.ident_pre(
                                "Array.map",
                                name(&["Array", "map"]),
                                vec![decl(&["Array", "map"])],
                            ),
                            vec![q.paren(OPEN, quoted_fun1(&q, tuple, first)), arr],
                        )
                    };
                    let arr = if is_kind("sepBy") {
                        let q = quot_of(m);
                        app(
                            &q,
                            q.ident_pre(
                                "mkSepArray",
                                name(&["mkSepArray"]),
                                vec![decl(&["Lean", "mkSepArray"])],
                            ),
                            vec![arr, get_sep_stx_from_splice(&a2)],
                        )
                    } else {
                        arr
                    };
                    let arr = bind_lets(m, &last, arr);
                    args = array_stx_builder_append(args, arr, append_name.clone());
                } else {
                    let q = quote_syntax(m, &a)?;
                    args = array_stx_builder_push(args, q);
                }
            }
            Ok(raw(&array_stx_builder_mk_node(m, args, &k)))
        }
        SyntaxView::Atom { val, .. } => {
            let q = quot_of(m);
            let f = q.ident_pre(
                "Syntax.atom",
                name(&["Syntax", "atom"]),
                vec![
                    decl(&["Lean", "Syntax", "atom"]),
                    namespace(&["Lean", "Syntax", "atom"]),
                ],
            );
            Ok(app(&q, f, vec![q.ident("info"), quote_string(val)]))
        }
        _ => Err(crate::elab::exception::unsupported_syntax_exception()),
    }
}

/// `match d₁, d₂, … with | p₁₁, p₁₂, … => rhs₁ | …` quoted (no motive, no generalizing).
fn quoted_match(q: &Quot, discrs: Vec<Syntax>, alts: Vec<(Vec<Syntax>, Syntax)>) -> Syntax {
    let discrs: Vec<Syntax> = discrs
        .into_iter()
        .map(|d| q.node(term_kind("matchDiscr"), vec![q.null(Vec::new()), d]))
        .collect();
    let alts: Vec<Syntax> = alts
        .into_iter()
        .map(|(pats, rhs)| {
            q.node(
                term_kind("matchAlt"),
                vec![
                    q.atom("|"),
                    q.null(vec![q.null(sep_array(pats, comma()))]),
                    q.atom("=>"),
                    rhs,
                ],
            )
        })
        .collect();
    q.node(
        term_kind("match"),
        vec![
            q.atom("match"),
            q.null(Vec::new()),
            q.null(Vec::new()),
            q.null(sep_array(discrs, comma())),
            q.atom("with"),
            q.node(term_kind("matchAlts"), vec![q.null(alts)]),
        ],
    )
}

/// Port entries of the quotation term elaborator.
pub mod quote_entries {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.quoteSyntax",
        boxed
    )]
    pub fn quote_syntax(m: &mut TermM<'_>, stx: Syntax) -> R<TSyntax> {
        super::quote_syntax(m, &stx).map(tsyntax)
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.mkSyntaxQuotation", boxed, red_arg(x0, x1, x6 borrowed, void), red_arg_boxed)]
    pub fn mk_syntax_quotation(m: &mut TermM<'_>, stx: Syntax, kind: Name) -> R<Syntax> {
        Ok(super::mk_syntax_quotation(m, stx, &kind))
    }
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.stxQuot.expand", boxed)]
    pub fn stx_quot_expand(m: &mut TermM<'_>, stx: Syntax) -> R<Syntax> {
        super::stx_quot_expand(m, &stx)
    }
    /// `floatOutAntiquotTerms stx` run from the state `bindLets`: the new state is the `let`
    /// of the last floated term (as a `TermElabM` function), or `bindLets` when none floated.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.floatOutAntiquotTerms",
        boxed
    )]
    pub fn float_out_antiquot_terms(
        m: &mut TermM<'_>,
        stx: Syntax,
        bind_lets: Obj,
    ) -> R<Prod<Syntax, Obj>> {
        let mut last = None;
        let stx = super::float_out_antiquot_terms(m, stx, &mut last)?;
        let state = match last {
            None => bind_lets,
            Some((a, e)) => lean_obj::closure::Closure::from_monadic_fn_with::<
                lean_types::monad::TermFamily,
            >(vec![a.into_obj(), e.into_obj()], 1, |m, caps, args| {
                let last = Some((
                    Syntax::from_obj(caps[0].clone()),
                    Syntax::from_obj(caps[1].clone()),
                ));
                Ok(super::bind_lets(m, &last, Syntax::from_obj(args[0].clone())).into_obj())
            })
            .into_obj(),
        };
        Ok(Prod::new(stx, state))
    }
}

/// `quote ks` for a list of names (`quoteList`).
pub(crate) fn quote_name_list_pub(xs: List<Name>) -> Syntax {
    quote_name_list(xs)
}

/// `mkPanicMessageWithDecl "Lean.Elab.Quotation" decl line col msg`.
pub(crate) fn panic_message_pub(decl: &str, line: u64, col: u64, msg: &str) -> LString {
    panic_message(decl, line, col, msg)
}

lean_obj::import! {
    /// `MessageData.ofList ms`.
    fn of_list(ms: List<MessageData>) -> MessageData = "l_Lean_MessageData_ofList"(ms);
    /// `List.head! xs` (its panic on an empty list included).
    pub(crate) fn list_head_bang(inst: &lean_types::init::prelude::Inhabited<TSyntax>, xs: &List<TSyntax>) -> TSyntax =
        "l_List_head_x21___redArg"(inst, xs);
}

/// `MessageData.ofList ms`.
pub(crate) fn message_of_list(ms: List<MessageData>) -> MessageData {
    of_list(ms)
}

/// `quoteList` at `String` (`quote fs` for a preresolved declaration's fields).
fn quote_string_list(xs: &List<LString>) -> Syntax {
    quote_list(xs.iter().map(quote_string).collect())
}

/// `quote p` for a preresolved name (`instance : Quote Syntax.Preresolved`):
/// `Syntax.Preresolved.namespace ns` or `Syntax.Preresolved.decl n fs`, unhygienically.
pub fn quote_preresolved(p: &lean_types::init::prelude::Preresolved) -> Syntax {
    use lean_types::init::prelude::PreresolvedView;
    let q = unhygienic_quot();
    match p.view() {
        PreresolvedView::Namespace { ns } => {
            let f = q.ident_pre(
                "Syntax.Preresolved.namespace",
                name(&["Syntax", "Preresolved", "namespace"]),
                vec![
                    decl(&["Lean", "Syntax", "Preresolved", "namespace"]),
                    namespace(&["Lean", "Syntax", "Preresolved", "namespace"]),
                ],
            );
            app(&q, f, vec![crate::elab::quot::quote_name(ns)])
        }
        PreresolvedView::Decl { n, fields } => {
            let f = q.ident_pre(
                "Syntax.Preresolved.decl",
                name(&["Syntax", "Preresolved", "decl"]),
                vec![
                    decl(&["Lean", "Syntax", "Preresolved", "decl"]),
                    namespace(&["Lean", "Syntax", "Preresolved", "decl"]),
                ],
            );
            app(
                &q,
                f,
                vec![crate::elab::quot::quote_name(n), quote_string_list(fields)],
            )
        }
        _ => unreachable!("Syntax.Preresolved has two constructors"),
    }
}

lean_obj::import! {
    /// `instQuotePreresolved._lam_0 f g` (its quoting function, the coercions it was given unused).
    pap fn inst_quote_preresolved_lam_0_pap(f: Obj, g: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_Term_Quotation_instQuotePreresolvedMkStr1__lean___lam__0" / 3;
}

/// Port entries of `instance : Quote Syntax.Preresolved`.
pub mod quote_preresolved_entries {
    use super::*;

    /// `instQuotePreresolved._lam_0 f g p`: `quote p`.
    #[lean_obj::lean_export("Lean.Elab.Term.Quotation.instQuotePreresolvedMkStr1_lean._lam_0")]
    pub fn lam_0(_f: Obj, _g: Obj, p: Obj) -> Obj {
        super::quote_preresolved(&lean_types::init::prelude::Preresolved::from_obj(p)).into_obj()
    }
    /// The instance: `Quote.mk` of the quoting function.
    #[lean_obj::lean_export(
        "Lean.Elab.Term.Quotation.instQuotePreresolvedMkStr1_lean",
        module = "Lean.Elab.Quotation"
    )]
    pub fn inst() -> lean_types::init::meta::defs::Quote<lean_types::init::prelude::Preresolved> {
        use lean_types::init::meta::defs::QuoteApi as _;
        lean_types::init::meta::defs::Quote::mk(
            inst_quote_preresolved_lam_0_pap(Obj::boxed(0), Obj::boxed(0)).into_obj(),
        )
    }
}

/// `quoteList` (`Init/Meta/Defs.lean`): `List.nil`, or `List.cons x xs` applications.
fn quote_list(items: Vec<Syntax>) -> Syntax {
    let nil = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_c_ident(name(&["List", "nil"])).into_obj(),
    );
    items.into_iter().rev().fold(nil, |rest, x| {
        Syntax::from_obj(
            slean_init::core_data::init::meta::defs::syntax_mk_c_app(
                name(&["List", "cons"]),
                LArray::from_vec(vec![x, rest]).into_obj(),
            )
            .into_obj(),
        )
    })
}

/// `quote preresolved`.
fn quote_preresolved_list(xs: List<lean_types::init::prelude::Preresolved>) -> Syntax {
    quote_list(xs.iter().map(quote_preresolved).collect())
}

/// `quote ks` for syntax kinds.
fn quote_name_list(xs: List<Name>) -> Syntax {
    quote_list(xs.iter().map(crate::elab::quot::quote_name).collect())
}

/// `logError msg` in `TermElabM`.
pub(crate) fn log_error(m: &mut TermM<'_>, msg: MessageData) -> R<()> {
    crate::core::rt::log::log_error(m, msg)
}

/// `panic msg` at `TermElabM Syntax`: Lean's panic with `instInhabitedTermElabM`'s default action,
/// which then runs.
pub(crate) fn panic_term_syntax(m: &mut TermM<'_>, msg: LString) -> R<Syntax> {
    let inst = crate::elab::term::term_elab_m::inst_inhabited_term_elab_m();
    let act: Obj = lean_types::externs::init::prelude::panic_core(&inst, msg);
    let r = lean_obj::closure::Closure::from_obj(act)
        .call(m, vec![])
        .map_err(Exception::from_obj)?;
    Ok(Syntax::from_obj(r))
}

/// `instance : Repr MatchResult`'s `reprPrec` (`instReprMatchResult._lam_0`): `covered _ e` shows
/// its flag, the other two constructors their names.
#[lean_obj::lean_export("Lean.Elab.Term.Quotation.instReprMatchResult._lam_0", boxed)]
pub fn inst_repr_match_result_lam_0(r: &Obj, _prec: &Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::elab::quotation::{MatchResult, MatchResultView};
    let text = |s: &str| Format::text(lean_obj::LString::new(s));
    match MatchResult::cast_ref(r).view() {
        MatchResultView::Covered { exhaustive, .. } => Format::append(
            text("covered _ "),
            text(if exhaustive { "true" } else { "false" }),
        ),
        MatchResultView::Uncovered => text("uncovered"),
        MatchResultView::Undecided => text("undecided"),
        #[allow(unreachable_patterns)]
        _ => unreachable!(),
    }
    .into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
        pap fn p_l_lean_elab_term_quotation_instreprmatchresult_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_Quotation_instReprMatchResult___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.Quotation.commandElab_stx_quot_", module = "Lean.Elab.Quotation")] pub c_l_lean_elab_term_quotation_commandelab_stx_quot "Lean.Elab.Term.Quotation.commandElab_stx_quot_" = {
        let v574_x_1 = s("ident");
        let v574_x_2 = c_l_private_lean_elab_quotation_0_lean_elab_term_quotation_floatoutantiquotterms_lam_0_closed_2();
        let v574_x_3 = s("Parser");
        let v574_x_4 = c_l_private_lean_elab_quotation_0_lean_elab_term_quotation_floatoutantiquotterms_lam_0_closed_0();
        let v575_x_1 = f_l_lean_name_mkstr4(v574_x_4.clone(), v574_x_3.clone(), v574_x_2.clone(), v574_x_1.clone());
        let v576_x_1 = ctor(8, [v575_x_1.clone()], 0).finish();
        let v573_x_1 = s("elab_stx_quot");
        let v576_x_2 = ctor(5, [v573_x_1.clone()], 0).finish();
        let v571_x_1 = s("andthen");
        let v576_x_3 = f_l_lean_name_mkstr1(v571_x_1.clone());
        let v577_x_1 = ctor(2, [v576_x_3.clone(), v576_x_2.clone(), v576_x_1.clone()], 0).finish();
        let v577_x_2 = nat(1022);
        let v569_x_1 = s("commandElab_stx_quot_");
        let v569_x_2 = s("Quotation");
        let v569_x_3 = c_l_private_lean_elab_quotation_0_lean_elab_term_quotation_floatoutantiquotterms_lam_0_closed_2();
        let v569_x_4 = s("Elab");
        let v569_x_5 = c_l_private_lean_elab_quotation_0_lean_elab_term_quotation_floatoutantiquotterms_lam_0_closed_0();
        let v577_x_3 = f_l_lean_name_mkstr5(v569_x_5.clone(), v569_x_4.clone(), v569_x_3.clone(), v569_x_2.clone(), v569_x_1.clone());
        ctor(3, [v577_x_3.clone(), v577_x_2.clone(), v577_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Term.Quotation.instReprMatchResult", module = "Lean.Elab.Quotation")] pub c_l_lean_elab_term_quotation_instreprmatchresult "Lean.Elab.Term.Quotation.instReprMatchResult" = { obj(p_l_lean_elab_term_quotation_instreprmatchresult_lam_0_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_quotation_0_lean_elab_term_quotation_floatoutantiquotterms_lam_0_closed_0 "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.floatOutAntiquotTerms._lam_0._closed_0" = {
        s("Lean")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_quotation_0_lean_elab_term_quotation_floatoutantiquotterms_lam_0_closed_2 "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.floatOutAntiquotTerms._lam_0._closed_2" = {
        s("Term")
    } }
}
