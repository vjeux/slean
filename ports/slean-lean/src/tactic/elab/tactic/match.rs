//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Match` (Lean/Elab/Tactic/Match.lean): the `match`
//! tactic, elaborated as `refine no_implicit_lambda% (match … with …)` with a `case` for each
//! alternative whose right-hand side is a tactic block.

use crate::tactic::elab::tactic::basic::{eval_tactic, get_main_tag, with_macro_expansion};
use crate::tactic::quote::{Q, with_fresh_macro_scope};
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::monad::{MetaM, TacticM};

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// A quotation's context in `TacticM` (the core context's reference, macro scope and quotation
/// context, which `liftMacroM` passes on).
fn quote(m: &MetaM<'_>) -> Q {
    Q::new(m.inner().ctx())
}

fn is_of_kind(stx: &Syntax, k: &LeanStatic<Name>) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k.get())
}

fn set_kind(stx: Syntax, k: &LeanStatic<Name>) -> Syntax {
    slean_init::core_data::init::prelude::syntax_set_kind(stx, k.get().clone())
}

/// `mkAuxiliaryMatchTerm parentTag matchTac` (run by `liftMacroM`): the `match` term, each
/// alternative's tactic block replaced by a fresh `?rhs` hole, and a `case` for each such hole.
fn mk_auxiliary_match_term(
    t: &mut TacticM<'_>,
    parent_tag: &Name,
    match_tac: &Syntax,
) -> (Syntax, Vec<Syntax>) {
    let match_alts = syntax::arg(match_tac, 5);
    let alts: Vec<Syntax> = syntax::args(&syntax::arg(&match_alts, 0))
        .iter()
        .cloned()
        .collect();
    let mut new_alts = Vec::new();
    let mut next_idx = 1usize;
    let mut new_cases = Vec::new();
    for alt in &alts {
        let alt = set_kind(alt.clone(), &K_MATCH_ALT);
        let hole_or_tactic_seq = syntax::arg(&alt, 3);
        // must generate a separate mvar for each `| $patGroup | ... => ...` as they can have
        // different local contexts
        for pat_group in syntax::sep_args(&syntax::arg(&alt, 1)) {
            let mut alt = syntax::set_arg(alt.clone(), 1, syntax::mk_null_node(vec![pat_group]));
            if is_of_kind(&hole_or_tactic_seq, &K_SYNTHETIC_HOLE) {
            } else if is_of_kind(&hole_or_tactic_seq, &K_HOLE) {
                let tag = if alts.len() > 1 {
                    let m = slean_init::core_data::init::meta::defs::name_append_index_after(
                        N_MATCH.get().clone(),
                        lean_obj::Nat::small(next_idx),
                    );
                    slean_init::core_data::init::prelude::name_append(parent_tag.clone(), m)
                } else {
                    parent_tag.clone()
                };
                let hole_name = slean_init::core_data::init::meta::defs::mk_ident_from(
                    &hole_or_tactic_seq,
                    tag,
                    false,
                );
                let q = quote(meta(t));
                let new_hole = q.node(
                    &K_SYNTHETIC_HOLE,
                    vec![q.atom("?"), Syntax::from_obj(hole_name.into_obj())],
                );
                next_idx += 1;
                alt = syntax::set_arg(alt, 3, new_hole);
            } else {
                let new_hole = with_fresh_macro_scope(meta(t), |m| {
                    let q = quote(m);
                    q.node(
                        &K_SYNTHETIC_HOLE,
                        vec![q.atom("?"), q.ident("rhs", N_RHS.get(), Vec::new())],
                    )
                });
                let new_hole_id = syntax::arg(&new_hole, 1);
                let q = quote(meta(t));
                // `case $newHoleId:ident =>%$(alt[2])
                //    with_annotate_state $(mkNullNode #[alt[0], alt[2]]) skip
                //    $holeOrTacticSeq`
                let annotate = q.node(
                    &K_WITH_ANNOTATE_STATE,
                    vec![
                        q.atom("with_annotate_state"),
                        syntax::mk_null_node(vec![syntax::arg(&alt, 0), syntax::arg(&alt, 2)]),
                        q.node(&K_SKIP, vec![q.atom("skip")]),
                    ],
                );
                let seq = q.node(
                    &K_TACTIC_SEQ,
                    vec![q.node(
                        &K_TACTIC_SEQ1_INDENTED,
                        vec![q.null(vec![
                            annotate,
                            q.null(Vec::new()),
                            hole_or_tactic_seq.clone(),
                        ])],
                    )],
                );
                let new_case = q.node(
                    &K_CASE,
                    vec![
                        q.atom("case"),
                        q.null(vec![q.node(
                            &K_CASE_ARG,
                            vec![
                                q.node(&K_BINDER_IDENT, vec![new_hole_id]),
                                q.null(Vec::new()),
                            ],
                        )]),
                        q.token("=>", &syntax::arg(&alt, 2)),
                        seq,
                    ],
                );
                new_cases.push(new_case);
                alt = syntax::set_arg(alt, 3, new_hole);
            }
            new_alts.push(alt);
        }
    }
    let result = set_kind(match_tac.clone(), &K_MATCH);
    let alts_node = slean_init::core_data::init::prelude::mk_node(
        K_MATCH_ALTS.get().clone(),
        lean_obj::LArray::from_vec(vec![syntax::mk_null_node(new_alts)]),
    );
    let result = syntax::set_arg(result, 5, Syntax::from_obj(alts_node.into_obj()));
    (result, new_cases)
}

/// `evalMatch`: the `match` tactic.
pub fn eval_match(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let tag = get_main_tag(t)?;
    let (match_term, cases_stx) = mk_auxiliary_match_term(t, &tag, stx);
    let q = quote(meta(t));
    let refine_match_term = q.node(
        &K_REFINE,
        vec![
            q.atom("refine"),
            q.node(
                &K_NO_IMPLICIT_LAMBDA,
                vec![q.atom("no_implicit_lambda%"), match_term],
            ),
        ],
    );
    let mut args = vec![refine_match_term];
    args.extend(cases_stx);
    let stx_new = syntax::mk_null_node(args);
    with_macro_expansion(t, stx, &stx_new, |t| eval_tactic(t, stx_new.clone()))
}

static K_MATCH_ALT: LeanStatic<Name> = LeanStatic::new();
static K_MATCH_ALTS: LeanStatic<Name> = LeanStatic::new();
static K_MATCH: LeanStatic<Name> = LeanStatic::new();
static K_SYNTHETIC_HOLE: LeanStatic<Name> = LeanStatic::new();
static K_HOLE: LeanStatic<Name> = LeanStatic::new();
static K_CASE: LeanStatic<Name> = LeanStatic::new();
static K_CASE_ARG: LeanStatic<Name> = LeanStatic::new();
static K_BINDER_IDENT: LeanStatic<Name> = LeanStatic::new();
static K_TACTIC_SEQ: LeanStatic<Name> = LeanStatic::new();
static K_TACTIC_SEQ1_INDENTED: LeanStatic<Name> = LeanStatic::new();
static K_WITH_ANNOTATE_STATE: LeanStatic<Name> = LeanStatic::new();
static K_SKIP: LeanStatic<Name> = LeanStatic::new();
static K_REFINE: LeanStatic<Name> = LeanStatic::new();
static K_NO_IMPLICIT_LAMBDA: LeanStatic<Name> = LeanStatic::new();
static N_MATCH: LeanStatic<Name> = LeanStatic::new();
static N_RHS: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    let d = crate::tactic::elab::deriving::dotted;
    let term = |s: &str| d(&["Lean", "Parser", "Term", s]);
    let tac = |s: &str| d(&["Lean", "Parser", "Tactic", s]);
    K_MATCH_ALT.set(term("matchAlt"));
    K_MATCH_ALTS.set(term("matchAlts"));
    K_MATCH.set(term("match"));
    K_SYNTHETIC_HOLE.set(term("syntheticHole"));
    K_HOLE.set(term("hole"));
    K_NO_IMPLICIT_LAMBDA.set(term("noImplicitLambda"));
    K_CASE.set(tac("case"));
    K_CASE_ARG.set(tac("caseArg"));
    K_BINDER_IDENT.set(d(&["Lean", "binderIdent"]));
    K_TACTIC_SEQ.set(tac("tacticSeq"));
    K_TACTIC_SEQ1_INDENTED.set(tac("tacticSeq1Indented"));
    K_WITH_ANNOTATE_STATE.set(tac("withAnnotateState"));
    K_SKIP.set(tac("skip"));
    K_REFINE.set(tac("refine"));
    N_MATCH.set(d(&["match"]));
    N_RHS.set(d(&["rhs"]));
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.match",
        decl = "Lean.Elab.Tactic.evalMatch",
        lean_src = "Lean/Elab/Tactic/Match.lean:53",
        range = "53:0-58:52",
        selection = "53:4-53:13"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalMatch", boxed)]
    pub fn eval_match(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_match(t, &stx)
    }
}
