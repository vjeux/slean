//! Port of Lean v4.36.0's `src/Lean/Elab/ConfigEval/Util.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0) on lean-obj's safe API: `makeStringMatcher`, the string decision tree of derived
//! evaluators.

#![forbid(unsafe_code)]

use crate::quot::{Quot, name};
use lean_obj::LString;
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `if c then t else e` in a quotation.
fn ite(q: &Quot, c: Syntax, t: Syntax, e: Syntax) -> Syntax {
    q.node(
        name(&["termIfThenElse"]),
        vec![q.atom("if"), c, q.atom("then"), t, q.atom("else"), e],
    )
}

/// `$discr <op> $(quote s)` (`term_==_`, `term_<_`).
fn cmp(q: &Quot, kind: &str, op: &str, discr: &Syntax, s: &LString) -> Syntax {
    let lit = lean_calls::init::meta::defs::mk_str_lit(
        s.clone(),
        lean_types::init::prelude::SourceInfo::none(),
    )
    .raw()
    .clone();
    q.node(name(&[kind]), vec![discr.clone(), q.atom(op), lit])
}

fn build(
    m: &mut TermM<'_>,
    discr: &Syntax,
    on_fail: &Syntax,
    start: usize,
    stop: usize,
    cases: &[(LString, Syntax)],
) -> R<Syntax> {
    if stop - start <= 5 {
        let mut res = on_fail.clone();
        for (s, body) in cases[start..stop].iter().rev() {
            let q = crate::syntax::term_quot(m);
            res = ite(&q, cmp(&q, "term_==_", "==", discr, s), body.clone(), res);
        }
        return Ok(res);
    }
    let mid = (start + stop) / 2;
    let s = cases[mid].0.clone();
    let low = build(m, discr, on_fail, start, mid, cases)?;
    let high = build(m, discr, on_fail, mid, stop, cases)?;
    let q = crate::syntax::term_quot(m);
    Ok(ite(&q, cmp(&q, "term_<_", "<", discr, &s), low, high))
}

/// `makeStringMatcher discr cases onFail`: `match discr with | s => body … | _ => onFail` as a
/// decision tree on the sorted strings.
pub fn make_string_matcher(
    m: &mut TermM<'_>,
    discr: &Syntax,
    cases: Vec<(LString, Syntax)>,
    on_fail: &Syntax,
) -> R<Syntax> {
    let mut cases = cases;
    cases.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    let n = cases.len();
    build(m, discr, on_fail, 0, n, &cases)
}

/// Port entry of `makeStringMatcher`.
pub mod entries {
    use super::*;
    use lean_types::Prod;
    use lean_types::init::prelude::TSyntax;

    /// `makeStringMatcher`.
    pub fn make_string_matcher(
        m: &mut TermM<'_>,
        discr: TSyntax,
        cases: lean_obj::LArray<Prod<LString, TSyntax>>,
        on_fail: TSyntax,
    ) -> R<TSyntax> {
        let cs: Vec<(LString, Syntax)> = cases
            .iter()
            .map(|p| (p.fst().clone(), p.snd().raw().clone()))
            .collect();
        let r = super::make_string_matcher(m, discr.raw(), cs, on_fail.raw())?;
        Ok(TSyntax::from_obj(r.into_obj()))
    }
}
