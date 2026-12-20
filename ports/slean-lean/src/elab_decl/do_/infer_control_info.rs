//! Port of Lean v4.37.0's `src/Lean/Elab/Do/InferControlInfo.lean` (Copyright (c) 2026 Lean FRO
//! LLC, Apache 2.0; author Sebastian Graf): the control effects (`break`, `continue`, early
//! `return`, reassignments, regular exits) of a `do` block. `ofElem` and `ofLetOrReassignArrow`
//! are syntax-quotation matches (alternatives that parse as `choice` nodes included). The
//! `ControlInfo` constants and its `ToMessageData` instance are built here (spec 002 FR16); its
//! derived `Inhabited` instance and its attribute stay compiled.

use crate::elab_decl::dm::R;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::TSyntax;
use lean_types::lean::elab::r#do::infer_control_info::{ControlInfo, ControlInfoApi};
use lean_types::monad::TermM;
use lean_types::{Option as LOption, OptionApi};

/// `ControlInfo.pure`: `{}`, one element falling through with one regular exit.
pub static PURE: lean_obj::LeanLazy<ControlInfo> = lean_obj::LeanLazy::new(|| {
    ControlInfo::mk(false, false, false, Nat::small(1), false, name_set_empty())
});

/// `ControlInfo.empty`: `{ numRegularExits := 0, noFallthrough := true }`.
pub static EMPTY: lean_obj::LeanLazy<ControlInfo> = lean_obj::LeanLazy::new(|| {
    ControlInfo::mk(false, false, false, Nat::small(0), true, name_set_empty())
});

fn name_set_empty()
-> lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::init::prelude::Name> {
    use slean_rt::containers::TreeSetExt;
    lean_types::lean_std::data::tree_set::basic::TreeSet::empty()
}

/// `ControlInfo.pure`.
#[lean_obj::lean_export(
    "Lean.Elab.Do.ControlInfo.pure",
    module = "Lean.Elab.Do.InferControlInfo"
)]
pub fn control_info_pure() -> ControlInfo {
    PURE.get().clone()
}

/// `ControlInfo.empty`.
#[lean_obj::lean_export(
    "Lean.Elab.Do.ControlInfo.empty",
    module = "Lean.Elab.Do.InferControlInfo"
)]
pub fn control_info_empty() -> ControlInfo {
    EMPTY.get().clone()
}

/// `{ : ControlInfo }`.
fn default_info() -> ControlInfo {
    PURE.get().clone()
}

/// `ControlInfo.sequence a b`: the info of `a; b`.
#[lean_obj::lean_export("Lean.Elab.Do.ControlInfo.sequence")]
pub fn control_info_sequence(a: ControlInfo, b: ControlInfo) -> ControlInfo {
    ControlInfo::mk(
        a.breaks() || b.breaks(),
        a.continues() || b.continues(),
        a.returns_early() || b.returns_early(),
        b.num_regular_exits().clone(),
        a.no_fallthrough() || b.no_fallthrough(),
        crate::data::data::name_map::basic::name_set_append(
            a.reassigns().clone(),
            b.reassigns().clone(),
        ),
    )
}

/// `ControlInfo.alternative a b`: the info of the branches `a | b`.
#[lean_obj::lean_export("Lean.Elab.Do.ControlInfo.alternative")]
pub fn control_info_alternative(a: ControlInfo, b: ControlInfo) -> ControlInfo {
    ControlInfo::mk(
        a.breaks() || b.breaks(),
        a.continues() || b.continues(),
        a.returns_early() || b.returns_early(),
        Nat::add(a.num_regular_exits(), b.num_regular_exits()),
        a.no_fallthrough() && b.no_fallthrough(),
        crate::data::data::name_map::basic::name_set_append(
            a.reassigns().clone(),
            b.reassigns().clone(),
        ),
    )
}

/// `InferControlInfo.ofLetOrReassign reassigned rhs? otherwise? body?`.
pub fn of_let_or_reassign(
    m: &mut TermM<'_>,
    reassigned: LArray<TSyntax>,
    rhs_q: LOption<TSyntax>,
    otherwise_q: LOption<TSyntax>,
    body_q: LOption<TSyntax>,
) -> R<ControlInfo> {
    let rhs = match rhs_q.get() {
        None => default_info(),
        Some(rhs) => of_elem(m, rhs.clone())?,
    };
    let otherwise = match otherwise_q.get() {
        None => default_info(),
        Some(otherwise) => of_seq(m, otherwise.clone())?,
    };
    let body = match body_q.get() {
        None => default_info(),
        Some(body) => of_seq(m, body.clone())?,
    };
    let info = control_info_sequence(rhs, control_info_alternative(body, otherwise));
    let reassigns = reassigned.iter().fold(info.reassigns().clone(), |s, x| {
        crate::data::data::name_map::basic::name_set_insert(
            s,
            crate::elab_decl::do_::basic::get_id(x),
        )
    });
    Ok(info.with_reassigns(reassigns))
}

thread_local! {
    static CONTROL_INFO_CACHE: std::cell::RefCell<Option<std::collections::HashMap<usize, ControlInfo>>> =
        const { std::cell::RefCell::new(None) };
}

/// Runs `k` with a fresh `ControlInfoCache` (`Lean.Elab.Do.ControlInfoCache`, Lean v4.38) active
/// for the `do` block so `of_seq` visits each `doSeq` pointer at most once.
pub(crate) fn with_control_info_cache<T>(k: impl FnOnce() -> T) -> T {
    let prev =
        CONTROL_INFO_CACHE.with(|c| c.borrow_mut().replace(std::collections::HashMap::new()));
    let res = k();
    CONTROL_INFO_CACHE.with(|c| *c.borrow_mut() = prev);
    res
}

/// `InferControlInfo.ofSeq stx`.
pub fn of_seq(m: &mut TermM<'_>, stx: TSyntax) -> R<ControlInfo> {
    let key = stx.as_obj().addr();
    if let Some(hit) =
        CONTROL_INFO_CACHE.with(|c| c.borrow().as_ref().and_then(|map| map.get(&key).cloned()))
    {
        return Ok(hit);
    }
    let mut info = default_info();
    for elem in crate::parser::safe::term_preds::entries::get_do_elems(stx).iter() {
        let e = of_elem(m, elem.clone())?;
        info = control_info_sequence(info, e);
    }
    CONTROL_INFO_CACHE.with(|c| {
        if let Some(map) = c.borrow_mut().as_mut() {
            map.insert(key, info.clone());
        }
    });
    Ok(info)
}

/// `InferControlInfo.ofOptionSeq stx?`.
pub fn of_option_seq(m: &mut TermM<'_>, stx_q: LOption<TSyntax>) -> R<ControlInfo> {
    match stx_q.get() {
        None => Ok(default_info()),
        Some(stx) => of_seq(m, stx.clone()),
    }
}

/// `inferControlInfoSeq doSeq`.
pub fn infer_control_info_seq(m: &mut TermM<'_>, do_seq: TSyntax) -> R<ControlInfo> {
    of_seq(m, do_seq)
}

/// `inferControlInfoElem doElem`.
pub fn infer_control_info_elem(m: &mut TermM<'_>, do_elem: TSyntax) -> R<ControlInfo> {
    of_elem(m, do_elem)
}

// ---- `ofElem` and `ofLetOrReassignArrow` (quotation-pattern matches). ----

use crate::elab_decl::dm::name_of;
use crate::elab_decl::do_::pattern_var::is_kind;
use lean_obj::{LeanLazy, Value};
use lean_types::init::prelude::{Name, Syntax};

macro_rules! kinds {
    ($($id:ident = [$($p:literal),*];)*) => {
        $(static $id: LeanLazy<Name> = LeanLazy::new(|| name_of(&[$($p),*]));)*
    };
}
kinds! {
    K_DO_BREAK = ["Lean", "Parser", "Term", "doBreak"];
    K_DO_CONTINUE = ["Lean", "Parser", "Term", "doContinue"];
    K_DO_RETURN = ["Lean", "Parser", "Term", "doReturn"];
    K_DO_EXPR = ["Lean", "Parser", "Term", "doExpr"];
    K_DO_NESTED = ["Lean", "Parser", "Term", "doNested"];
    K_DO_LET = ["Lean", "Parser", "Term", "doLet"];
    K_DO_HAVE = ["Lean", "Parser", "Term", "doHave"];
    K_DO_LET_REC = ["Lean", "Parser", "Term", "doLetRec"];
    K_DO_LET_ELSE = ["Lean", "Parser", "Term", "doLetElse"];
    K_DO_LET_ARROW = ["Lean", "Parser", "Term", "doLetArrow"];
    K_CHOICE = ["choice"];
    K_DO_ERASED = ["Lean", "Parser", "Term", "doErased"];
    K_DO_ERASED_ARROW = ["Lean", "Parser", "Term", "doErasedArrow"];
    K_DO_REASSIGN = ["Lean", "Parser", "Term", "doReassign"];
    K_DO_REASSIGN_ARROW = ["Lean", "Parser", "Term", "doReassignArrow"];
    K_DO_MATCH = ["Lean", "Parser", "Term", "doMatch"];
    K_DO_IF = ["Lean", "Parser", "Term", "doIf"];
    K_DO_UNLESS = ["Lean", "Parser", "Term", "doUnless"];
    K_DO_FOR = ["Lean", "Parser", "Term", "doFor"];
    K_DO_REPEAT = ["Lean", "Parser", "Term", "doRepeat"];
    K_DO_TRY = ["Lean", "Parser", "Term", "doTry"];
    K_DO_SKIP = ["Lean", "Parser", "Term", "InternalSyntax", "doSkip"];
    K_DO_DBG_TRACE = ["Lean", "Parser", "Term", "doDbgTrace"];
    K_DO_ASSERT = ["Lean", "Parser", "Term", "doAssert"];
    K_DO_DEBUG_ASSERT = ["Lean", "Parser", "Term", "doDebugAssert"];
    K_DO_ASSERTION = ["Lean", "Parser", "Term", "doAssertion"];
    K_DO_MATCH_EXPR = ["Lean", "Parser", "Term", "doMatchExpr"];
    K_DO_LET_EXPR = ["Lean", "Parser", "Term", "doLetExpr"];
    K_DO_LET_META_EXPR = ["Lean", "Parser", "Term", "doLetMetaExpr"];
    K_LET_CONFIG = ["Lean", "Parser", "Term", "letConfig"];
    K_LET_DECL = ["Lean", "Parser", "Term", "letDecl"];
    K_GROUP = ["group"];
    K_LET_REC_DECLS = ["Lean", "Parser", "Term", "letRecDecls"];
    K_LET_REC_DECL = ["Lean", "Parser", "Term", "letRecDecl"];
    K_LET_ID_DECL_NO_BINDERS = ["Lean", "Parser", "Term", "letIdDeclNoBinders"];
    K_LET_PAT_DECL = ["Lean", "Parser", "Term", "letPatDecl"];
    K_DO_ID_DECL = ["Lean", "Parser", "Term", "doIdDecl"];
    K_DO_PAT_DECL = ["Lean", "Parser", "Term", "doPatDecl"];
    K_DEPENDENT_PARAM = ["Lean", "Parser", "Term", "dependentParam"];
    K_GENERALIZING_PARAM = ["Lean", "Parser", "Term", "generalizingParam"];
    K_MATCH_ALTS = ["Lean", "Parser", "Term", "matchAlts"];
    K_MATCH_ALT = ["Lean", "Parser", "Term", "matchAlt"];
    K_DO_LOOP_INVARIANT = ["Lean", "Parser", "Term", "doLoopInvariant"];
    K_DO_LOOP_DECREASING = ["Lean", "Parser", "Term", "doLoopDecreasing"];
    K_DO_FOR_DECL = ["Lean", "Parser", "Term", "doForDecl"];
    K_DO_FINALLY = ["Lean", "Parser", "Term", "doFinally"];
    K_DO_CATCH = ["Lean", "Parser", "Term", "doCatch"];
    K_DO_CATCH_MATCH = ["Lean", "Parser", "Term", "doCatchMatch"];
    K_MATCH_EXPR_ALTS = ["Lean", "Parser", "Term", "matchExprAlts"];
    K_MATCH_EXPR_ALT = ["Lean", "Parser", "Term", "matchExprAlt"];
    K_MATCH_EXPR_ELSE_ALT = ["Lean", "Parser", "Term", "matchExprElseAlt"];
    K_MATCH_EXPR_PAT = ["Lean", "Parser", "Term", "matchExprPat"];
    K_HOLE = ["Lean", "Parser", "Term", "hole"];
    K_IDENT = ["ident"];
    K_TYPE_SPEC = ["Lean", "Parser", "Term", "typeSpec"];
}

fn ts(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn sarg(s: &Syntax, i: u64) -> Syntax {
    crate::elab_decl::do_::basic::arg(s, i)
}

fn mnull(s: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

/// `$[…]?` of an `n`-node splice: `Some(None)`, `Some(Some node)`, or `None` (no match).
fn opt_n(s: &Syntax, n: usize) -> Option<Option<Syntax>> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(s) {
        Some(None)
    } else if mnull(s, n) {
        Some(Some(s.clone()))
    } else {
        None
    }
}

/// `$[$x:k]?`.
fn opt_kind(s: &Syntax, k: &'static LeanLazy<Name>) -> Option<Option<Syntax>> {
    match opt_n(s, 1)? {
        None => Some(None),
        Some(n) => {
            let x = sarg(&n, 0);
            if is_kind(&x, k) { Some(Some(x)) } else { None }
        }
    }
}

/// `$[: $_]?` (`optType`: an optional `typeSpec`).
fn opt_type_ok(s: &Syntax) -> bool {
    opt_kind(s, &K_TYPE_SPEC).is_some()
}

fn info_mk(
    breaks: bool,
    continues: bool,
    returns_early: bool,
    exits: usize,
    no_fallthrough: bool,
) -> ControlInfo {
    default_info()
        .with_breaks(breaks)
        .with_continues(continues)
        .with_returns_early(returns_early)
        .with_num_regular_exits(Nat::small(exits))
        .with_no_fallthrough(no_fallthrough)
}

/// `(matchAltExpr| | $[$_,*]|* => $rhs)`: the alternative's right-hand side.
fn match_alt_rhs(alt: &Syntax) -> Option<Syntax> {
    if is_kind(alt, &K_MATCH_ALT) {
        Some(sarg(alt, 3))
    } else {
        None
    }
}

/// `InferControlInfo.ofElem stx`: the control information of a `do` element.
pub fn of_elem(m: &mut TermM<'_>, stx: TSyntax) -> R<ControlInfo> {
    let s = Syntax::from_obj(stx.clone().into_obj());
    let env = term_env(m);
    let (env2, s2) = (env.clone(), s.clone());
    let x = lean_obj::closure::Closure::from_fn_local(2, move |args| {
        crate::elab::util::expand_macro_impl_q(
            env2.clone(),
            s2.clone(),
            lean_types::init::prelude::Context::cast_ref(&args[0]),
            lean_types::init::prelude::State::from_obj(args[1].clone()),
        )
        .into_obj()
    });
    let r = LOption::<
        lean_types::Prod<
            Name,
            lean_types::init::prelude::Except<lean_types::init::prelude::Exception, Syntax>,
        >,
    >::from_obj(crate::elab::util::lift_macro_m(m, &x.into_obj())?);
    if let Some(p) = r.get() {
        let stx_new_q = p.view().1.clone();
        let y = lean_obj::closure::Closure::from_fn_local(2, move |args| {
            use lean_types::init::prelude::ResultApi;
            type MR = lean_types::init::prelude::Result<
                lean_types::init::prelude::Exception,
                lean_types::init::prelude::State,
                Syntax,
            >;
            let st = lean_types::init::prelude::State::from_obj(args[1].clone());
            match stx_new_q.view() {
                lean_types::init::prelude::ExceptView::Error { a0: e } => {
                    MR::error(e.clone(), st).into_obj()
                }
                lean_types::init::prelude::ExceptView::Ok { a0: v } => {
                    MR::ok(v.clone(), st).into_obj()
                }
            }
        });
        let stx_new = Syntax::from_obj(crate::elab::util::lift_macro_m(m, &y.into_obj())?);
        return of_elem(m, ts(stx_new));
    }
    // Lean v4.38 (`InferControlInfo.lean`): expand nested actions before inferring control info
    // so `ofElem` sees lifted actions and advances macro scopes identically to stock.
    let expanded = {
        use lean_types::ListApi as _;
        crate::elab_decl::do_::basic::expand_nested_actions_export(
            m,
            &lean_types::List::nil(),
            stx.clone(),
        )?
    };
    let (lifts, stx2) = expanded.view();
    if !lifts.is_empty() {
        let mut info = default_info();
        for elem in lifts.iter() {
            let e = of_elem(m, elem.clone())?;
            info = control_info_sequence(info, e);
        }
        let e = of_elem(m, stx2.clone())?;
        return Ok(control_info_sequence(info, e));
    }
    if let Some(info) = of_elem_match(m, &s)? {
        return Ok(info);
    }
    of_elem_default(m, stx)
}

/// The `match` of `ofElem` without its fallback: `None` when no alternative matches.
fn of_elem_match(m: &mut TermM<'_>, s: &Syntax) -> R<Option<ControlInfo>> {
    let k = slean_init::core_data::init::prelude::syntax_get_kind(s.clone());
    let is = |kk: &'static LeanLazy<Name>| crate::elab_decl::dm::name_eq(&k, kk.get());
    if is(&K_DO_BREAK) {
        return Ok(Some(info_mk(true, false, false, 0, true)));
    }
    if is(&K_DO_CONTINUE) {
        return Ok(Some(info_mk(false, true, false, 0, true)));
    }
    if is(&K_DO_RETURN) {
        // `(doElem| return $[$_]?)`
        if opt_n(&sarg(s, 1), 1).is_none() {
            return Ok(None);
        }
        return Ok(Some(info_mk(false, false, true, 0, true)));
    }
    if is(&K_DO_EXPR) {
        // `(doExpr| $e:term)`
        let e = ts(sarg(s, 0));
        if let Some(p) = crate::elab_decl::do_::forward_syntax::forward_match_app_q(e).get() {
            use lean_types::lean::elab::r#do::forward_syntax::ForwardArgApi;
            // The last arg is a `do + resume $body` block. Depending on the function, it might or
            // might not be called.
            let body = of_seq(m, p.view().1.body().clone())?;
            return Ok(Some(
                body.with_no_fallthrough(false)
                    .with_num_regular_exits(Nat::small(1)),
            ));
        }
        return Ok(Some(default_info().with_num_regular_exits(Nat::small(1))));
    }
    if is(&K_DO_NESTED) {
        return Ok(Some(of_seq(m, ts(sarg(s, 1)))?));
    }
    let pure = || Ok(Some(PURE.get().clone()));
    if is(&K_DO_LET) {
        // `(doElem| let $[mut]? $_:letConfig $_:letDecl)`
        if opt_n(&sarg(s, 1), 1).is_some()
            && is_kind(&sarg(s, 2), &K_LET_CONFIG)
            && is_kind(&sarg(s, 3), &K_LET_DECL)
        {
            return pure();
        }
        return Ok(None);
    }
    if is(&K_DO_HAVE) {
        // `(doElem| have $_:letConfig $_:letDecl)`
        if is_kind(&sarg(s, 1), &K_LET_CONFIG) && is_kind(&sarg(s, 2), &K_LET_DECL) {
            return pure();
        }
        return Ok(None);
    }
    if is(&K_DO_LET_REC) {
        // `(doElem| let rec $_:letRecDecl)`
        let d = sarg(s, 1);
        if is_kind(&sarg(s, 0), &K_GROUP)
            && is_kind(&d, &K_LET_REC_DECLS)
            && mnull(&sarg(&d, 0), 1)
            && is_kind(&sarg(&sarg(&d, 0), 0), &K_LET_REC_DECL)
        {
            return pure();
        }
        return Ok(None);
    }
    if is(&K_DO_LET_ELSE) {
        // `(doElem| let $[mut]? $_:letConfig $_ := $_ | $otherwise $(body?)?)`
        if opt_n(&sarg(s, 1), 1).is_some() && is_kind(&sarg(s, 2), &K_LET_CONFIG) {
            let otherwise = ts(sarg(s, 7));
            let body_q = slean_init::core_data::init::prelude::syntax_get_optional_q(&sarg(s, 8))
                .get()
                .cloned()
                .map(ts);
            return Ok(Some(of_let_or_reassign(
                m,
                LArray::new(),
                LOption::none(),
                LOption::some(otherwise),
                LOption::from_option(body_q),
            )?));
        }
        return Ok(None);
    }
    if is(&K_DO_LET_ARROW) {
        // `(doElem| let $[mut]? $_:letConfig $decl)`
        if opt_n(&sarg(s, 1), 1).is_some() && is_kind(&sarg(s, 2), &K_LET_CONFIG) {
            return Ok(Some(of_let_or_reassign_arrow(m, false, ts(sarg(s, 3)))?));
        }
        return Ok(None);
    }
    if is(&K_CHOICE) {
        // `(doElem| erased $[mut]? $_)` parses as a choice between `doErasedArrow` and `doErased`.
        if is_kind(&sarg(s, 0), &K_DO_ERASED_ARROW) && is_kind(&sarg(s, 1), &K_DO_ERASED) {
            let (a, b) = (sarg(s, 0), sarg(s, 1));
            if opt_n(&sarg(&a, 1), 1).is_some() && opt_n(&sarg(&b, 1), 1).is_some() {
                return pure();
            }
        }
        return Ok(None);
    }
    if is(&K_DO_REASSIGN) {
        let d = sarg(s, 0);
        // `(doElem| $decl:letIdDeclNoBinders)`
        if is_kind(&d, &K_LET_ID_DECL_NO_BINDERS) {
            let vars = crate::elab_decl::do_::pattern_var::get_let_id_decl_vars(m, &ts(d))?;
            return Ok(Some(of_let_or_reassign(
                m,
                vars,
                LOption::none(),
                LOption::none(),
                LOption::none(),
            )?));
        }
        // `(doElem| $decl:letPatDecl)`
        if is_kind(&d, &K_LET_PAT_DECL) {
            let vars = crate::elab_decl::do_::pattern_var::get_let_pat_decl_vars(m, &ts(d))?;
            return Ok(Some(of_let_or_reassign(
                m,
                vars,
                LOption::none(),
                LOption::none(),
                LOption::none(),
            )?));
        }
        return Ok(None);
    }
    if is(&K_DO_REASSIGN_ARROW) {
        // `(doElem| $decl:doIdDecl)` / `(doElem| $decl:doPatDecl)`
        let d = sarg(s, 0);
        if is_kind(&d, &K_DO_ID_DECL) || is_kind(&d, &K_DO_PAT_DECL) {
            return Ok(Some(of_let_or_reassign_arrow(m, true, ts(d))?));
        }
        return Ok(None);
    }
    if is(&K_DO_MATCH) {
        // `(doElem| match $[(dependent := $_)]? $[(generalizing := $_)]? $(_)? $_,* with $alts:matchAlt*)`
        if opt_kind(&sarg(s, 1), &K_DEPENDENT_PARAM).is_none()
            || opt_kind(&sarg(s, 2), &K_GENERALIZING_PARAM).is_none()
            || !is_kind(&sarg(s, 6), &K_MATCH_ALTS)
        {
            return Ok(None);
        }
        let mut info = EMPTY.get().clone();
        for alt in
            slean_init::core_data::init::prelude::syntax_get_args(&sarg(&sarg(s, 6), 0)).iter()
        {
            let Some(rhs) = match_alt_rhs(alt) else {
                return crate::elab_decl::do_::basic::throw_unsupported_syntax();
            };
            let rhs_info = of_seq(m, ts(rhs))?;
            info = control_info_alternative(info, rhs_info);
        }
        return Ok(Some(info));
    }
    if is(&K_DO_IF) {
        // `(doElem| if $_:doIfCond then $thenSeq $[else if $_:doIfCond then $thenSeqs]* $[else $elseSeq?]?)`
        let mut then_seqs = Vec::new();
        for g in slean_init::core_data::init::prelude::syntax_get_args(&sarg(s, 4)).iter() {
            if !(is_kind(g, &K_GROUP) && is_kind(&sarg(g, 0), &K_GROUP)) {
                return Ok(None);
            }
            then_seqs.push(sarg(g, 3));
        }
        let Some(else_q) = opt_n(&sarg(s, 5), 2) else {
            return Ok(None);
        };
        let then_seq = sarg(s, 3);
        let mut info = of_option_seq(m, LOption::from_option(else_q.map(|n| ts(sarg(&n, 1)))))?;
        // Since doIfLetBind does not allow `doElem`, `cond` always has default `ControlInfo`.
        for t in then_seqs.into_iter().rev() {
            let then_info = of_seq(m, ts(t))?;
            info = control_info_alternative(then_info, info);
        }
        let then_info = of_seq(m, ts(then_seq))?;
        return Ok(Some(control_info_alternative(then_info, info)));
    }
    if is(&K_DO_UNLESS) {
        // `(doElem| unless $_ do $elseSeq)`
        let e = of_seq(m, ts(sarg(s, 3)))?;
        return Ok(Some(control_info_alternative(default_info(), e)));
    }
    if is(&K_DO_FOR) {
        // `(doElem| for $[$[$_ :]? $_ in $_],* $[$_:doLoopInvariant]? $[$_:doLoopDecreasing]? do $bodySeq)`
        for d in slean_init::core_data::init::prelude::syntax_get_args(&sarg(s, 1))
            .iter()
            .step_by(2)
        {
            if !(is_kind(d, &K_DO_FOR_DECL) && opt_n(&sarg(d, 0), 2).is_some()) {
                return Ok(None);
            }
        }
        if opt_kind(&sarg(s, 2), &K_DO_LOOP_INVARIANT).is_none()
            || opt_kind(&sarg(s, 3), &K_DO_LOOP_DECREASING).is_none()
        {
            return Ok(None);
        }
        let info = of_seq(m, ts(sarg(s, 5)))?;
        // keep only reassigns and returnsEarly
        return Ok(Some(
            info.with_num_regular_exits(Nat::small(1))
                .with_continues(false)
                .with_breaks(false)
                .with_no_fallthrough(false),
        ));
    }
    if is(&K_DO_REPEAT) {
        // `(doRepeat| repeat $[$_:doLoopInvariant]? $[$_:doLoopDecreasing]? $bodySeq)`
        if opt_kind(&sarg(s, 1), &K_DO_LOOP_INVARIANT).is_none()
            || opt_kind(&sarg(s, 2), &K_DO_LOOP_DECREASING).is_none()
        {
            return Ok(None);
        }
        let info = of_seq(m, ts(sarg(s, 3)))?;
        let breaks = info.breaks();
        return Ok(Some(
            info.with_num_regular_exits(Nat::small(if breaks { 1 } else { 0 }))
                .with_continues(false)
                .with_breaks(false)
                .with_no_fallthrough(!breaks),
        ));
    }
    if is(&K_DO_TRY) {
        // `(doElem| try $trySeq:doSeq $[$catches]* $[finally $finSeq?]?)`
        let Some(fin_q) = opt_kind(&sarg(s, 3), &K_DO_FINALLY) else {
            return Ok(None);
        };
        let mut info = of_seq(m, ts(sarg(s, 1)))?;
        for c in slean_init::core_data::init::prelude::syntax_get_args(&sarg(s, 2)).iter() {
            if is_kind(c, &K_DO_CATCH) && opt_n(&sarg(c, 2), 2).is_some() {
                // `(doCatch| catch $_ $[: $_]? => $catchSeq)`
                let catch_info = of_seq(m, ts(sarg(c, 4)))?;
                info = control_info_alternative(catch_info, info);
            } else if is_kind(c, &K_DO_CATCH_MATCH) && is_kind(&sarg(c, 1), &K_MATCH_ALTS) {
                // `(doCatchMatch| catch $matchAlts:matchAlt*)`
                for alt in
                    slean_init::core_data::init::prelude::syntax_get_args(&sarg(&sarg(c, 1), 0))
                        .iter()
                {
                    let Some(rhs) = match_alt_rhs(alt) else {
                        return crate::elab_decl::do_::basic::throw_unsupported_syntax();
                    };
                    let catch_info = of_seq(m, ts(rhs))?;
                    info = control_info_alternative(info, catch_info);
                }
            } else {
                let msg = crate::elab_decl::dm::msg(vec![
                    crate::elab_decl::dm::text("Not a catch or catch match: "),
                    crate::elab_decl::dm::text(&syntax_to_string(c)),
                ]);
                return crate::elab_decl::do_::basic::term_throw_error(m, msg);
            }
        }
        let fin_info = of_option_seq(m, LOption::from_option(fin_q.map(|f| ts(sarg(&f, 1)))))?;
        return Ok(Some(control_info_sequence(info, fin_info)));
    }
    if is(&K_DO_SKIP)
        || is(&K_DO_DBG_TRACE)
        || is(&K_DO_ASSERT)
        || is(&K_DO_DEBUG_ASSERT)
        || is(&K_DO_ASSERTION)
    {
        return pure();
    }
    if is(&K_DO_MATCH_EXPR) {
        // `(doElem| match_expr $[(meta := false)]? $_ with $[| $_:matchExprPat => $rhsSeqs]* | _ => $elseSeq)`
        let alts = sarg(s, 4);
        let else_alt = sarg(&alts, 1);
        if opt_n(&sarg(s, 1), 5).is_none()
            || !is_kind(&alts, &K_MATCH_EXPR_ALTS)
            || !is_kind(&else_alt, &K_MATCH_EXPR_ELSE_ALT)
            || !is_kind(&sarg(&else_alt, 1), &K_HOLE)
        {
            return Ok(None);
        }
        let mut rhs_seqs = Vec::new();
        for a in slean_init::core_data::init::prelude::syntax_get_args(&sarg(&alts, 0)).iter() {
            if !(is_kind(a, &K_MATCH_EXPR_ALT) && is_kind(&sarg(a, 1), &K_MATCH_EXPR_PAT)) {
                return Ok(None);
            }
            rhs_seqs.push(sarg(a, 3));
        }
        let mut info = of_seq(m, ts(sarg(&else_alt, 3)))?;
        for r in rhs_seqs {
            let rhs_info = of_seq(m, ts(r))?;
            info = control_info_alternative(rhs_info, info);
        }
        return Ok(Some(info));
    }
    if is(&K_DO_LET_EXPR) || is(&K_DO_LET_META_EXPR) {
        // `(doElem| let_expr $_ := $_ | $otherwise $(body?)?)` / `(doElem| let_expr $_ ← $_ | …)`
        // rhs is always just a term
        let otherwise_info = of_seq(m, ts(sarg(s, 5)))?;
        let body_info =
            match slean_init::core_data::init::prelude::syntax_get_optional_q(&sarg(s, 6)).get() {
                None => default_info(),
                Some(b) => of_seq(m, ts(b.clone()))?,
            };
        return Ok(Some(control_info_alternative(otherwise_info, body_info)));
    }
    Ok(None)
}

/// `ofElem`'s fallback: the `@[doElem_control_info]` handlers registered for the element's kind.
fn of_elem_default(m: &mut TermM<'_>, stx: TSyntax) -> R<ControlInfo> {
    use lean_types::ListApi;
    use lean_types::lean::keyed_decls_attribute::AttributeEntryApi;
    let s = Syntax::from_obj(stx.clone().into_obj());
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(s.clone());
    let env = term_env(m);
    let handlers = crate::env::keyed_decls_attribute::get_entries(
        crate::lean_globals::lean::elab::r#do::infer_control_info::CONTROL_INFO_ELEM_ATTRIBUTE
            .get(),
        env,
        &kind,
    );
    for handler in handlers.iter() {
        let f = lean_obj::closure::Closure::cast_ref(handler.value()).clone();
        // Lean v4.38: `ControlInfoHandler := DoElem → ReaderT ControlInfoCache TermElabM ControlInfo`.
        let empty_buckets =
            lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![lean_obj::Obj::boxed(0); 8]);
        let empty_map = lean_obj::Obj::new_ctor(
            0,
            [lean_obj::Nat::small(0).into_obj(), empty_buckets.into_obj()],
            0,
        )
        .finish();
        let cache_ref = lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty_map)
            .as_obj()
            .clone();
        let cache =
            lean_types::lean::elab::r#do::infer_control_info::ControlInfoCache::from_obj(cache_ref);
        match f.call(m, vec![stx.clone().into_obj(), cache.into_obj()]) {
            Ok(info) => return Ok(ControlInfo::from_obj(info)),
            Err(ex) => {
                let ex = lean_types::lean::exception::Exception::from_obj(ex);
                if is_unsupported_syntax(&ex) {
                    continue;
                }
                return Err(ex);
            }
        }
    }
    let msg = crate::elab_decl::dm::msg(vec![
        crate::elab_decl::dm::text("No `ControlInfo` inference handler found for `"),
        crate::data::vocab::message::message_of_name(kind.clone()),
        crate::elab_decl::dm::text("` in syntax "),
        crate::data::vocab::message::indent_d(crate::elab_decl::dm::of_syntax(&s)),
        crate::elab_decl::dm::text("\nRegister a handler with `@[doElem_control_info "),
        crate::data::vocab::message::message_of_name(kind),
        crate::elab_decl::dm::text("]`."),
    ]);
    crate::elab_decl::do_::basic::term_throw_error(m, msg)
}

/// `InferControlInfo.ofLetOrReassignArrow reassignment decl`.
pub fn of_let_or_reassign_arrow(
    m: &mut TermM<'_>,
    reassignment: bool,
    decl: TSyntax,
) -> R<ControlInfo> {
    let d = Syntax::from_obj(decl.clone().into_obj());
    // `(doIdDecl| $x:ident $[: $_]? ← $rhs)`
    if is_kind(&d, &K_DO_ID_DECL) && is_kind(&sarg(&d, 0), &K_IDENT) && opt_type_ok(&sarg(&d, 1)) {
        let x = ts(sarg(&d, 0));
        let reassigns = if reassignment {
            LArray::new().push(x)
        } else {
            LArray::new()
        };
        return of_let_or_reassign(
            m,
            reassigns,
            LOption::some(ts(sarg(&d, 3))),
            LOption::none(),
            LOption::none(),
        );
    }
    // `(doPatDecl| $pattern $[: $_]? ← $rhs $[| $otherwise? $[$body??]?]?)`
    if is_kind(&d, &K_DO_PAT_DECL) && opt_type_ok(&sarg(&d, 1)) {
        let tail = sarg(&d, 4);
        let parts = match opt_n(&tail, 3) {
            None => None,
            Some(None) => Some((None, None)),
            Some(Some(t)) => match opt_n(&sarg(&t, 2), 1) {
                None => None,
                Some(b) => Some((Some(ts(sarg(&t, 1))), b.map(|b| ts(sarg(&b, 0))))),
            },
        };
        if let Some((otherwise_q, body_q)) = parts {
            let reassigns = if reassignment {
                crate::elab_decl::do_::pattern_var::get_pattern_vars_ex(m, ts(sarg(&d, 0)))?
            } else {
                LArray::new()
            };
            return of_let_or_reassign(
                m,
                reassigns,
                LOption::some(ts(sarg(&d, 3))),
                LOption::from_option(otherwise_q),
                LOption::from_option(body_q),
            );
        }
    }
    let msg = crate::elab_decl::dm::msg(vec![
        crate::elab_decl::dm::text("Not a let or reassignment declaration: "),
        crate::elab_decl::dm::text(&syntax_to_string(&d)),
    ]);
    crate::elab_decl::do_::basic::term_throw_error(m, msg)
}

fn term_env(m: &TermM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::core_m::StateApi as _;
    m.inner().inner().with_state(|s| s.env().clone())
}

/// `toString stx` (`ToString Syntax`).
fn syntax_to_string(s: &Syntax) -> String {
    let f = lean_obj::closure::Closure::cast_ref(
        slean_init::lean_globals::init::data::format::syntax::INST_TO_STRING
            .get()
            .as_obj(),
    )
    .clone();
    lean_obj::LString::from_obj(f.apply1(s.clone().into_obj()))
        .as_str()
        .to_string()
}

/// `catchInternalId unsupportedSyntaxExceptionId`'s test.
fn is_unsupported_syntax(ex: &lean_types::lean::exception::Exception) -> bool {
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
    match ex.view() {
        lean_types::lean::exception::ExceptionView::Internal { id, .. } => {
            id.idx() == crate::elab_decl::do_::basic::unsupported_syntax_id().idx()
        }
        _ => false,
    }
}

// ----- `instToMessageDataControlInfo` (spec 002 FR16) -----

type Md = lean_types::lean::message::MessageData;

macro_rules! s_msg {
    ($name:ident, $s:expr) => {
        static $name: lean_obj::LeanLazy<Md> = lean_obj::LeanLazy::new(|| {
            crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
                $s,
            ))
        });
    };
}
s_msg!(M_BREAKS, "breaks: ");
s_msg!(M_CONTINUES, ", continues: ");
s_msg!(M_RETURNS_EARLY, ",\n    returnsEarly: ");
s_msg!(M_NUM_REGULAR_EXITS, ", numRegularExits: ");
s_msg!(M_NO_FALLTHROUGH, ",\n    noFallthrough: ");
s_msg!(M_REASSIGNS, ", reassigns: ");
static S_TRUE: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("true"));
static S_FALSE: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("false"));

fn compose(a: Md, b: Md) -> Md {
    use lean_types::lean::message::MessageDataApi;
    Md::compose(a, b)
}

fn text_msg(s: lean_obj::LString) -> Md {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(s))
}

fn bool_msg(b: bool) -> Md {
    text_msg(if b {
        S_TRUE.get().clone()
    } else {
        S_FALSE.get().clone()
    })
}

/// `instToMessageDataControlInfo`'s fold step for `reassigns.toList` (`_lam_0`): `a :: acc`.
#[lean_obj::lean_export("Lean.Elab.Do.instToMessageDataControlInfo._lam_0")]
pub fn inst_to_message_data_control_info_lam_0(
    a: lean_obj::Obj,
    _b: lean_obj::Obj,
    acc: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::ListApi;
    lean_types::List::<lean_obj::Obj>::cons(a, lean_types::List::from_obj(acc)).into_obj()
}

/// `instToMessageDataControlInfo`'s function (`_lam_1`, given the fold step): the flags, the
/// regular exits and the reassigned names.
#[lean_obj::lean_export("Lean.Elab.Do.instToMessageDataControlInfo._lam_1")]
pub fn inst_to_message_data_control_info_lam_1(
    _step: lean_obj::Obj,
    info: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::ListApi;
    use slean_rt::containers::TreeSetExt;
    let info = ControlInfo::from_obj(info);
    let m = compose(M_BREAKS.get().clone(), bool_msg(info.breaks()));
    let m = compose(m, M_CONTINUES.get().clone());
    let m = compose(m, bool_msg(info.continues()));
    let m = compose(m, M_RETURNS_EARLY.get().clone());
    let m = compose(m, bool_msg(info.returns_early()));
    let m = compose(m, M_NUM_REGULAR_EXITS.get().clone());
    let m = compose(
        m,
        text_msg(slean_init::core_data::init::data::repr::nat_repr_fast(
            info.num_regular_exits().clone(),
        )),
    );
    let m = compose(m, M_NO_FALLTHROUGH.get().clone());
    let m = compose(m, bool_msg(info.no_fallthrough()));
    let m = compose(m, M_REASSIGNS.get().clone());
    // `reassigns.toList`: the names in order (`foldr` consing each one).
    let names: Vec<Md> = info.reassigns().foldl(Vec::new(), |mut v, n| {
        v.push(crate::data::vocab::message::message_of_name(n.clone()));
        v
    });
    compose(
        m,
        crate::data::vocab::message::message_of_list(lean_types::List::from_vec(names)),
    )
    .into_obj()
}

lean_obj::import! {
    pap fn inst_to_message_data_control_info_lam_0_pap() -> lean_obj::closure::Closure =
        "l_Lean_Elab_Do_instToMessageDataControlInfo___lam__0" / 3;
    pap fn inst_to_message_data_control_info_lam_1_pap(step: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1" / 2;
}

static INST_TO_MESSAGE_DATA_CONTROL_INFO: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| {
        use lean_obj::Value;
        let step = inst_to_message_data_control_info_lam_0_pap().into_obj();
        inst_to_message_data_control_info_lam_1_pap(step).into_obj()
    });

/// `instToMessageDataControlInfo`: its function as a closure.
#[lean_obj::lean_export(
    "Lean.Elab.Do.instToMessageDataControlInfo",
    module = "Lean.Elab.Do.InferControlInfo"
)]
pub fn inst_to_message_data_control_info() -> lean_obj::Obj {
    INST_TO_MESSAGE_DATA_CONTROL_INFO.get().clone()
}

// ----- `mkControlInfoElemAttributeUnsafe` -----

static N_BUILTIN_DO_ELEM_CONTROL_INFO: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::elab_decl::dm::name_of(&["builtin_doElem_control_info"]));
static N_DO_ELEM_CONTROL_INFO: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::elab_decl::dm::name_of(&["doElem_control_info"]));
static N_PARSER_TERM_DO_ELEM: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| {
        crate::elab_decl::dm::name_of(&["Lean", "Parser", "Term", "doElem"])
    });
static N_CONTROL_INFO_HANDLER: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| {
        crate::elab_decl::dm::name_of(&["Lean", "Elab", "Do", "ControlInfoHandler"])
    });
static S_CONTROL_INFO_INFERENCE: lean_obj::LeanLazy<lean_obj::LString> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("control info inference"));

/// `mkControlInfoElemAttributeUnsafe ref`: the `doElem_control_info` elaboration attribute.
#[lean_obj::lean_export("Lean.Elab.Do.mkControlInfoElemAttributeUnsafe", io, boxed)]
pub fn mk_control_info_elem_attribute_unsafe(
    r#ref: lean_types::init::prelude::Name,
) -> Result<
    lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    crate::elab::util::mk_elab_attribute(
        N_BUILTIN_DO_ELEM_CONTROL_INFO.get().clone(),
        N_DO_ELEM_CONTROL_INFO.get().clone(),
        N_PARSER_TERM_DO_ELEM.get().clone(),
        N_CONTROL_INFO_HANDLER.get().clone(),
        S_CONTROL_INFO_INFERENCE.get().clone(),
        r#ref,
    )
}

pub mod control_info_map_consts {
    use super::*;
    use lean_obj::Value as _;
    use lean_obj::cst::boxed;
    use lean_types::lean::elab::r#do::infer_control_info::ControlInfoCache;
    use slean_rt::containers::PersistentHashMapExt as _;

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Elab.Do.InferControlInfo.ofLetOrReassign", boxed)]
    pub fn of_let_or_reassign_export(
        m: &mut lean_types::monad::InferControlInfoM<'_>,
        reassigned: LArray<TSyntax>,
        rhs_q: LOption<TSyntax>,
        otherwise_q: LOption<TSyntax>,
        body_q: LOption<TSyntax>,
    ) -> R<ControlInfo> {
        of_let_or_reassign(m.inner_mut(), reassigned, rhs_q, otherwise_q, body_q)
    }

    #[lean_obj::lean_export("Lean.Elab.Do.InferControlInfo.ofSeq", boxed)]
    pub fn of_seq_export(
        m: &mut lean_types::monad::InferControlInfoM<'_>,
        stx: TSyntax,
    ) -> R<ControlInfo> {
        of_seq(m.inner_mut(), stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Do.InferControlInfo.ofOptionSeq", boxed)]
    pub fn of_option_seq_export(
        m: &mut lean_types::monad::InferControlInfoM<'_>,
        stx_q: LOption<TSyntax>,
    ) -> R<ControlInfo> {
        of_option_seq(m.inner_mut(), stx_q)
    }

    #[lean_obj::lean_export("Lean.Elab.Do.inferControlInfoSeq", boxed)]
    pub fn infer_control_info_seq_export(
        m: &mut lean_types::monad::InferControlInfoM<'_>,
        stx: TSyntax,
    ) -> R<ControlInfo> {
        infer_control_info_seq(m.inner_mut(), stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Do.inferControlInfoElem", boxed)]
    pub fn infer_control_info_elem_export(
        m: &mut lean_types::monad::InferControlInfoM<'_>,
        stx: TSyntax,
    ) -> R<ControlInfo> {
        infer_control_info_elem(m.inner_mut(), stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Do.InferControlInfo.ofElem", boxed)]
    pub fn of_elem_export(
        m: &mut lean_types::monad::InferControlInfoM<'_>,
        stx: TSyntax,
    ) -> R<ControlInfo> {
        of_elem(m.inner_mut(), stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Do.InferControlInfo.ofLetOrReassignArrow", boxed)]
    pub fn of_let_or_reassign_arrow_export(
        m: &mut lean_types::monad::InferControlInfoM<'_>,
        reassignment: bool,
        decl: TSyntax,
    ) -> R<ControlInfo> {
        of_let_or_reassign_arrow(m.inner_mut(), reassignment, decl)
    }
    lean_obj::lean_const! {
        #[lean_obj::lean_export("_private.Lean.Elab.Do.InferControlInfo.0.Lean.Elab.Do.ControlInfoMapPointed", module = "Lean.Elab.Do.InferControlInfo")]
        pub c_control_info_map_pointed "_private.Lean.Elab.Do.InferControlInfo.0.Lean.Elab.Do.ControlInfoMapPointed" = { boxed(0) }
    }
    lean_obj::import! {
        fn f_l_lean_mkptrmap_redarg(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkPtrMap___redArg";
    }
    lean_obj::lean_const! {
        #[lean_obj::lean_export("_private.Lean.Elab.Do.InferControlInfo.0.Lean.Elab.Do.ControlInfoMap.empty.unsafe_1", module = "Lean.Elab.Do.InferControlInfo")]
        pub c_control_info_map_empty_unsafe_1 "_private.Lean.Elab.Do.InferControlInfo.0.Lean.Elab.Do.ControlInfoMap.empty.unsafe_1" = {
            let x_1 = lean_obj::cst::boxed(64);
            f_l_lean_mkptrmap_redarg(&x_1)
        }
    }
    lean_obj::lean_const! {
        #[lean_obj::lean_export("Lean.Elab.Do.ControlInfoMap.empty", module = "Lean.Elab.Do.InferControlInfo")]
        pub c_control_info_map_empty "Lean.Elab.Do.ControlInfoMap.empty" = {
            c_control_info_map_empty_unsafe_1()
        }
    }
}
