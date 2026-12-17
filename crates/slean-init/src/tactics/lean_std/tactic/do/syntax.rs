//! Port of Lean v4.36.0's `src/Std/Tactic/Do/Syntax.lean` (Copyright Lean FRO, LLC, Apache 2.0):
//! `MCasesPat.parse` and `MRefinePat.parse`, the proof mode's patterns read off their syntax
//! (`mcases`, `mintro`, `mrefine`, `mexists`).

use crate::core_data::init::meta::defs::{expand_macros_with, not_by_tactic, syntax_get_sep_args};
use lean_obj::{LString, LeanLazy, Value};
use lean_types::init::prelude::{
    Context as MacroContext, Exception as MacroException, ExceptionApi, Name, NameApi,
    Result as EStateResult, ResultApi, ResultView, State as MacroState, Syntax, SyntaxView,
    TSyntax, TSyntaxApi,
};
use lean_types::lean_std::tactic::r#do::syntax::{
    MCasesPat, MCasesPatApi, MRefinePat, MRefinePatApi,
};
use lean_types::{List, ListApi};

type MacroResult<T> = EStateResult<MacroException, MacroState, T>;

fn tactic_kind(s: &str) -> Name {
    ["Lean", "Parser", "Tactic", s]
        .iter()
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
}

macro_rules! kinds {
    ($($id:ident = $s:literal;)*) => {
        $(static $id: LeanLazy<Name> = LeanLazy::new(|| tactic_kind($s));)*
    };
}

kinds! {
    CASES_ONE = "mcasesPat_";
    CASES_CLEAR = "mcasesPat-";
    CASES_TUPLE = "mcasesPat⟨_⟩";
    CASES_PURE = "mcasesPat⌜_⌝";
    CASES_STATEFUL = "mcasesPat□_";
    CASES_PAREN = "mcasesPat(_)";
    CASES_ALTS = "mcasesPatAlts";
    REFINE_ONE = "mrefinePat_";
    REFINE_HOLE = "mrefinePat?_";
    REFINE_TUPLE = "mrefinePat⟨_⟩";
    REFINE_PURE = "mrefinePat⌜_⌝";
    REFINE_STATEFUL = "mrefinePat□_";
    REFINE_PAREN = "mrefinePat(_)";
    REFINE_PATS = "mrefinePats";
}

/// The arguments of `stx` when it is a node of kind `k` with `n` of them: the shape a quotation
/// pattern of that syntax matches.
fn node<'a>(stx: &'a Syntax, k: &'static LeanLazy<Name>, n: usize) -> Option<&'a [Syntax]> {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } if kind == k.get() && args.len() == n => {
            Some(args.as_slice())
        }
        _ => None,
    }
}

fn tsyntax(stx: &Syntax) -> TSyntax {
    TSyntax::mk(stx.clone())
}

/// `args.mapM f |>.map (·.toList)`: every element's pattern, or none if one has none.
fn map_all<T>(args: &lean_obj::LArray<Syntax>, f: impl Fn(&Syntax) -> Option<T>) -> Option<Vec<T>> {
    args.iter().map(f).collect()
}

/// `MCasesPat.parse.go`.
fn cases_go(stx: &Syntax) -> Option<MCasesPat> {
    if let Some(a) = node(stx, &CASES_ONE, 1) {
        return Some(MCasesPat::one(tsyntax(&a[0])));
    }
    if node(stx, &CASES_CLEAR, 1).is_some() {
        return Some(MCasesPat::clear());
    }
    if let Some(a) = node(stx, &CASES_TUPLE, 3) {
        let args = map_all(&syntax_get_sep_args(&a[1]), cases_go_alts)?;
        return Some(MCasesPat::tuple(List::from_vec(args)));
    }
    if let Some(a) = node(stx, &CASES_PURE, 3) {
        return Some(MCasesPat::pure(tsyntax(&a[1])));
    }
    if let Some(a) = node(stx, &CASES_STATEFUL, 2) {
        return Some(MCasesPat::stateful(tsyntax(&a[1])));
    }
    if let Some(a) = node(stx, &CASES_PAREN, 3) {
        return cases_go_alts(&a[1]);
    }
    None
}

/// `MCasesPat.parse.goAlts`: one alternative is that pattern, several are `.alts`.
fn cases_go_alts(stx: &Syntax) -> Option<MCasesPat> {
    let a = node(stx, &CASES_ALTS, 1)?;
    let args = syntax_get_sep_args(&a[0]);
    if let [only] = args.as_slice() {
        return cases_go(only);
    }
    Some(MCasesPat::alts(List::from_vec(map_all(&args, cases_go)?)))
}

/// `MRefinePat.parse.go`.
fn refine_go(stx: &Syntax) -> Option<MRefinePat> {
    if let Some(a) = node(stx, &REFINE_ONE, 1) {
        return Some(MRefinePat::one(tsyntax(&a[0])));
    }
    if let Some(a) = node(stx, &REFINE_HOLE, 2) {
        return Some(MRefinePat::hole(tsyntax(&a[1])));
    }
    if let Some(a) = node(stx, &REFINE_TUPLE, 3) {
        let pats = node(&a[1], &REFINE_PATS, 1)?;
        let args = map_all(&syntax_get_sep_args(&pats[0]), refine_go)?;
        return Some(MRefinePat::tuple(List::from_vec(args)));
    }
    if let Some(a) = node(stx, &REFINE_PURE, 3) {
        return Some(MRefinePat::pure(tsyntax(&a[1])));
    }
    if let Some(a) = node(stx, &REFINE_STATEFUL, 2) {
        return Some(MRefinePat::stateful(tsyntax(&a[1])));
    }
    if let Some(a) = node(stx, &REFINE_PAREN, 3) {
        return refine_go(&a[1]);
    }
    None
}

/// `match go ⟨← expandMacros pat⟩ with | none => Macro.throwUnsupported | some pat => return pat`.
fn parse_with<T: Value>(
    pat: TSyntax,
    go: impl Fn(&Syntax) -> Option<T>,
    ctx: &MacroContext,
    s: MacroState,
) -> MacroResult<T> {
    let r = expand_macros_with(pat.raw().clone(), &not_by_tactic, ctx, s);
    let (stx, s) = match r.view() {
        ResultView::Ok { a0, a1 } => (a0.clone(), a1.clone()),
        _ => return MacroResult::from_obj(r.into_obj()),
    };
    match go(&stx) {
        Some(p) => MacroResult::ok(p, s),
        None => MacroResult::error(MacroException::unsupported_syntax(), s),
    }
}

/// `Lean.Parser.Tactic.MCasesPat.parse`.
#[lean_obj::lean_export("Lean.Parser.Tactic.MCasesPat.parse", boxed)]
pub fn m_cases_pat_parse(
    pat: TSyntax,
    ctx: &MacroContext,
    s: MacroState,
) -> MacroResult<MCasesPat> {
    parse_with(pat, cases_go, ctx, s)
}

/// `Lean.Parser.Tactic.MRefinePat.parse`.
#[lean_obj::lean_export("Lean.Parser.Tactic.MRefinePat.parse", boxed)]
pub fn m_refine_pat_parse(
    pat: TSyntax,
    ctx: &MacroContext,
    s: MacroState,
) -> MacroResult<MRefinePat> {
    parse_with(pat, refine_go, ctx, s)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::LArray;
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    use lean_types::lean_std::tactic::r#do::syntax::{MCasesPatView, MRefinePatView};

    fn mk(k: &'static LeanLazy<Name>, args: Vec<Syntax>) -> Syntax {
        Syntax::node(SourceInfo::none(), k.get().clone(), LArray::from_vec(args))
    }

    fn atom(s: &str) -> Syntax {
        Syntax::atom(SourceInfo::none(), LString::new(s))
    }

    fn null(args: Vec<Syntax>) -> Syntax {
        let null = Name::str(Name::anonymous(), LString::new("null"));
        Syntax::node(SourceInfo::none(), null, LArray::from_vec(args))
    }

    /// `binderIdent` stands for itself: the patterns keep it as it is.
    fn h() -> Syntax {
        atom("h")
    }

    fn shape(p: &MCasesPat) -> String {
        let list = |args: &List<MCasesPat>| args.iter().map(shape).collect::<Vec<_>>().join(" ");
        match p.view() {
            MCasesPatView::One { .. } => "one".into(),
            MCasesPatView::Clear => "clear".into(),
            MCasesPatView::Tuple { args } => format!("tuple[{}]", list(args)),
            MCasesPatView::Alts { args } => format!("alts[{}]", list(args)),
            MCasesPatView::Pure { .. } => "pure".into(),
            MCasesPatView::Stateful { .. } => "stateful".into(),
        }
    }

    fn rshape(p: &MRefinePat) -> String {
        match p.view() {
            MRefinePatView::One { .. } => "one".into(),
            MRefinePatView::Tuple { args } => {
                let parts: Vec<String> = args.iter().map(rshape).collect();
                format!("tuple[{}]", parts.join(" "))
            }
            MRefinePatView::Pure { .. } => "pure".into(),
            MRefinePatView::Stateful { .. } => "stateful".into(),
            MRefinePatView::Hole { .. } => "hole".into(),
        }
    }

    /// spec 002 FR29: `MCasesPat.parse.go` and `MRefinePat.parse.go` read the proof mode's
    /// patterns off their syntax as Std.Tactic.Do.Syntax's quotation patterns do: a one-element
    /// alternative is that element, several are `.alts`, and syntax of another kind is none.
    #[test]
    fn the_proof_mode_patterns_read_as_lean_reads_them() {
        let one = || mk(&CASES_ONE, vec![h()]);
        let clear = || mk(&CASES_CLEAR, vec![atom("-")]);
        let alts = |ps: Vec<Syntax>| {
            let mut args = Vec::new();
            for (i, p) in ps.into_iter().enumerate() {
                if i > 0 {
                    args.push(atom("|"));
                }
                args.push(p);
            }
            mk(&CASES_ALTS, vec![null(args)])
        };
        let tuple = mk(
            &CASES_TUPLE,
            vec![
                atom("⟨"),
                null(vec![alts(vec![one()]), atom(","), alts(vec![clear()])]),
                atom("⟩"),
            ],
        );
        assert_eq!(
            cases_go(&tuple).map(|p| shape(&p)).as_deref(),
            Some("tuple[one clear]")
        );
        let paren = mk(
            &CASES_PAREN,
            vec![atom("("), alts(vec![one(), clear()]), atom(")")],
        );
        assert_eq!(
            cases_go(&paren).map(|p| shape(&p)).as_deref(),
            Some("alts[one clear]")
        );
        let pure = mk(&CASES_PURE, vec![atom("⌜"), h(), atom("⌝")]);
        assert_eq!(cases_go(&pure).map(|p| shape(&p)).as_deref(), Some("pure"));
        let stateful = mk(&CASES_STATEFUL, vec![atom("□"), h()]);
        assert_eq!(
            cases_go(&stateful).map(|p| shape(&p)).as_deref(),
            Some("stateful")
        );
        assert!(cases_go(&h()).is_none());
        // An argument of another kind makes the whole tuple none.
        let bad = mk(&CASES_TUPLE, vec![atom("⟨"), null(vec![one()]), atom("⟩")]);
        assert!(cases_go(&bad).is_none());

        let rone = || mk(&REFINE_ONE, vec![h()]);
        let hole = mk(&REFINE_HOLE, vec![atom("?"), h()]);
        let rtuple = mk(
            &REFINE_TUPLE,
            vec![
                atom("⟨"),
                mk(&REFINE_PATS, vec![null(vec![rone(), atom(","), hole])]),
                atom("⟩"),
            ],
        );
        assert_eq!(
            refine_go(&rtuple).map(|p| rshape(&p)).as_deref(),
            Some("tuple[one hole]")
        );
        let rparen = mk(&REFINE_PAREN, vec![atom("("), rone(), atom(")")]);
        assert_eq!(
            refine_go(&rparen).map(|p| rshape(&p)).as_deref(),
            Some("one")
        );
        let rpure = mk(&REFINE_PURE, vec![atom("⌜"), h(), atom("⌝")]);
        assert_eq!(
            refine_go(&rpure).map(|p| rshape(&p)).as_deref(),
            Some("pure")
        );
        assert!(refine_go(&clear()).is_none());
    }
}
