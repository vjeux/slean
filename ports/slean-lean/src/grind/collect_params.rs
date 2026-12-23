//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/CollectParams.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the parameters, anchors and E-matching rounds of a
//! generated `grind` tactic script, for the single-shot `finish only [...]` and the top-level
//! `grind only [...]` suggestions. The syntax patterns are checked as Lean's compiled quotation
//! patterns check them.
//!
//! Safe code over CoreM and lean-types syntax views.

use crate::grind::handles::Res;
use lean_obj::{LArray, LString, Nat};
use lean_types::List;
use lean_types::init::prelude::{Name, SourceInfo, Syntax, SyntaxApi, SyntaxView, TSyntax};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

names! {
    K_SORRY = "Lean.Parser.Tactic.Grind.sorry";
    K_NEXT = "Lean.Parser.Tactic.Grind.next";
    K_SEQ = "Lean.Parser.Tactic.Grind.grindSeq";
    K_SEQ1 = "Lean.Parser.Tactic.Grind.grindSeq1Indented";
    K_STEP = "Lean.Parser.Tactic.Grind.grindStep";
    K_CASES = "Lean.Parser.Tactic.Grind.cases";
    K_USE = "Lean.Parser.Tactic.Grind.use";
    K_INSTANTIATE = "Lean.Parser.Tactic.Grind.instantiate";
    K_THM = "Lean.Parser.Tactic.Grind.thm";
    K_ANCHOR = "Lean.Parser.Tactic.anchor";
    K_GRIND_LEMMA = "Lean.Parser.Tactic.grindLemma";
    K_GRIND_LEMMA_MIN = "Lean.Parser.Tactic.grindLemmaMin";
    K_GRIND_PARAM = "Lean.Parser.Tactic.grindParam";
    K_FINISH = "Lean.Parser.Tactic.Grind.finish";
    K_GRIND = "Lean.Parser.Tactic.grind";
    K_NUM = "num";
    K_NULL = "null";
    K_RING = "Lean.Parser.Tactic.Grind.ring";
    K_LIA = "Lean.Parser.Tactic.Grind.lia";
    K_LINARITH = "Lean.Parser.Tactic.Grind.linarith";
    K_AC = "Lean.Parser.Tactic.Grind.ac";
    K_MBTC = "Lean.Parser.Tactic.Grind.mbtc";
    K_DONE = "Lean.Parser.Tactic.Grind.done";
    K_SKIP = "Lean.Parser.Tactic.Grind.skip";
    K_INTROS = "Lean.Parser.Tactic.Grind.symIntros";
    K_BY_CONTRA = "Lean.Parser.Tactic.Grind.symByContra";
    K_CONFIG_ITEM = "Lean.Parser.Tactic.configItem";
    K_VAL_CONFIG_ITEM = "Lean.Parser.Tactic.valConfigItem";
    EMATCH = "ematch";
}

fn k_grind_ns(s: &str) -> Name {
    Name::str(
        Name::str(
            Name::str(
                Name::str(Name::anonymous(), LString::new("Lean")),
                LString::new("Parser"),
            ),
            LString::new("Tactic"),
        ),
        LString::new("Grind"),
    )
    .pipe(|n| Name::str(n, LString::new(s)))
}

trait Pipe: Sized {
    fn pipe<R>(self, f: impl FnOnce(Self) -> R) -> R {
        f(self)
    }
}
impl<T> Pipe for T {}

fn kind(s: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), k)
}

fn arg(s: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(s, &Nat::small(i))
}

fn null_with(s: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

/// `Syntax.isNone`.
fn is_none(s: &Syntax) -> bool {
    match s.view() {
        SyntaxView::Node { kind, args, .. } => kind == K_NULL.get() && args.is_empty(),
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// `Syntax.getArgs`.
fn args(s: &Syntax) -> Vec<Syntax> {
    match s.view() {
        SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

/// `getSepElems`: the elements of a separated list (its even positions).
fn sep_elems(v: Vec<Syntax>) -> Vec<Syntax> {
    v.into_iter().step_by(2).collect()
}

fn ref_info(m: &mut CoreM<'_>) -> SourceInfo {
    let r = crate::core::rt::core_m::CoreOps::ref_(m);
    slean_init::core_data::init::prelude::source_info_from_ref(&r, false)
}

fn node(info: &SourceInfo, k: &Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(info.clone(), k.clone(), LArray::from_vec(args))
}

fn atom(info: &SourceInfo, s: &str) -> Syntax {
    Syntax::atom(info.clone(), LString::new(s))
}

/// `Collector.State`.
#[derive(Default)]
struct State {
    params: Vec<Syntax>,
    anchors: Vec<Syntax>,
    has_sorry: bool,
    /// E-matching rounds performed since the last case-split in the current branch.
    rounds: usize,
    /// Maximum value of `rounds` in all branches.
    max_rounds: usize,
}

/// `Collector.pushRound`: an E-matching round recorded.
fn push_round(s: &mut State) {
    s.rounds += 1;
    s.max_rounds = s.max_rounds.max(s.rounds);
}

/// `Collector.resetRounds`: a case-split recorded (like `grind`, it resets the round counter).
fn reset_rounds(s: &mut State) {
    s.rounds = 0;
}

/// `Collector.pushParam p`.
fn push_param(s: &mut State, p: Syntax) {
    if !s
        .params
        .iter()
        .any(|q| slean_init::core_data::init::meta::defs::syntax_struct_eq(q, &p))
    {
        s.params.push(p);
    }
}

/// `Collector.pushAnchor a`.
fn push_anchor(s: &mut State, a: Syntax) {
    if !s
        .anchors
        .iter()
        .any(|q| slean_init::core_data::init::meta::defs::syntax_struct_eq(q, &a))
    {
        s.anchors.push(a);
    }
}

/// `Collector.collectInstantiateParams params`.
fn collect_instantiate_params(m: &mut CoreM<'_>, s: &mut State, params: Vec<Syntax>) {
    for p in sep_elems(params) {
        if !kind(&p, K_THM.get()) {
            continue;
        }
        let a = arg(&p, 0);
        if kind(&a, K_GRIND_LEMMA.get()) || kind(&a, K_GRIND_LEMMA_MIN.get()) {
            let info = ref_info(m);
            push_param(s, node(&info, K_GRIND_PARAM.get(), vec![a]));
        } else if kind(&a, K_ANCHOR.get()) {
            push_anchor(s, a);
        }
    }
}

/// The tactics of the steps of `seq` (a `grindSeq` of indented steps) that are `tac` or
/// `tac | filter` (the others are skipped).
fn seq_tactics(seq: &Syntax) -> Vec<Syntax> {
    if !kind(seq, K_SEQ.get()) {
        return Vec::new();
    }
    let s1 = arg(seq, 0);
    if !kind(&s1, K_SEQ1.get()) {
        return Vec::new();
    }
    let mut r = Vec::new();
    for step in sep_elems(args(&arg(&s1, 0))) {
        if !kind(&step, K_STEP.get()) {
            continue;
        }
        let tac = arg(&step, 0);
        let filter = arg(&step, 1);
        if !is_none(&filter) && !(null_with(&filter, 2) && null_with(&arg(&filter, 1), 1)) {
            continue;
        }
        r.push(tac);
    }
    r
}

/// `Collector.isAlternative tac`: `next => …` or `· …`.
fn is_alternative(tac: &Syntax) -> bool {
    (kind(tac, K_NEXT.get()) && null_with(&arg(tac, 1), 0)) || kind(tac, &k_grind_ns("grind·_"))
}

/// `Collector.collect tac`: the parameters, anchors and E-matching rounds of a generated tactic (a
/// tactic it does not know counts as one E-matching round).
fn collect(m: &mut CoreM<'_>, s: &mut State, tac: &Syntax) {
    if kind(tac, K_SORRY.get()) {
        s.has_sorry = true;
    } else if kind(tac, K_NEXT.get()) && null_with(&arg(tac, 1), 0) {
        collect_seq(m, s, &seq_tactics(&arg(tac, 3)));
    } else if kind(tac, &k_grind_ns("grind·_")) {
        collect_seq(m, s, &seq_tactics(&arg(tac, 1)));
    } else if kind(tac, &k_grind_ns("grind_<;>_")) {
        collect(m, s, &arg(tac, 0));
        collect(m, s, &arg(tac, 2));
    } else if kind(tac, K_CASES.get())
        && ((kind(&arg(tac, 1), &k_grind_ns("grind_ref_"))
            && kind(&arg(&arg(tac, 1), 0), K_ANCHOR.get()))
            || (kind(&arg(tac, 1), &k_grind_ns("grind_ref__/__"))
                && kind(&arg(&arg(tac, 1), 0), K_ANCHOR.get())
                && kind(&arg(&arg(tac, 1), 2), K_NUM.get())))
    {
        push_anchor(s, arg(&arg(tac, 1), 0));
        reset_rounds(s);
    } else if kind(tac, K_USE.get()) {
        push_round(s);
        collect_instantiate_params(m, s, args(&arg(tac, 2)));
    } else if kind(tac, K_INSTANTIATE.get())
        && (is_none(&arg(tac, 1)) || null_with(&arg(tac, 1), 1))
        && (is_none(&arg(tac, 2)) || null_with(&arg(tac, 2), 1))
    {
        push_round(s);
        let params = arg(tac, 3);
        if !is_none(&params) && null_with(&params, 3) {
            collect_instantiate_params(m, s, args(&arg(&params, 1)));
        }
    } else if [
        K_RING.get(),
        K_LIA.get(),
        K_LINARITH.get(),
        K_AC.get(),
        K_MBTC.get(),
        K_DONE.get(),
        K_SKIP.get(),
        K_BY_CONTRA.get(),
    ]
    .into_iter()
    .any(|k| kind(tac, k))
        || (kind(tac, K_INTROS.get()) && is_none(&arg(tac, 1)))
    {
    } else {
        push_round(s);
    }
}

/// `Collector.collectSeq tacs`: consecutive `·` and `next` tactics are the alternatives of a
/// case-split, each starting with the case-split's E-matching round counter.
fn collect_seq(m: &mut CoreM<'_>, s: &mut State, tacs: &[Syntax]) {
    let mut i = 0;
    while i < tacs.len() {
        if is_alternative(&tacs[i]) {
            let rounds = s.rounds;
            let mut rounds_after = rounds;
            while i < tacs.len() && is_alternative(&tacs[i]) {
                s.rounds = rounds;
                collect(m, s, &tacs[i]);
                rounds_after = rounds_after.max(s.rounds);
                i += 1;
            }
            s.rounds = rounds_after;
        } else {
            collect(m, s, &tacs[i]);
            i += 1;
        }
    }
}

/// `collectParamsCore seq`: whether the script has a `sorry`, its parameters, its anchors as
/// parameters, and the maximum number of E-matching rounds between case-splits in a branch.
fn collect_params_core(
    m: &mut CoreM<'_>,
    seq: &List<TSyntax>,
) -> (bool, Vec<Syntax>, Vec<Syntax>, usize) {
    let mut s = State::default();
    let tacs: Vec<Syntax> = seq
        .iter()
        .map(|t| Syntax::from_obj(t.clone().into_obj()))
        .collect();
    collect_seq(m, &mut s, &tacs);
    let anchors = s
        .anchors
        .into_iter()
        .map(|a| {
            let info = ref_info(m);
            node(&info, K_GRIND_PARAM.get(), vec![a])
        })
        .collect();
    (s.has_sorry, s.params, anchors, s.max_rounds)
}

/// `[$params,*]`: `"["`, the parameters separated by `mkAtom ","`, `"]"`.
fn brackets(info: &SourceInfo, params: Vec<Syntax>) -> Syntax {
    let mut elems = Vec::with_capacity(2 * params.len());
    for (i, p) in params.into_iter().enumerate() {
        if i > 0 {
            elems.push(Syntax::atom(SourceInfo::none(), LString::new(",")));
        }
        elems.push(p);
    }
    node(
        info,
        K_NULL.get(),
        vec![
            atom(info, "["),
            node(info, K_NULL.get(), elems),
            atom(info, "]"),
        ],
    )
}

/// `mkFinishTactic seq extraParams`: `finish only [params]` with the script's parameters and
/// anchors, then `extraParams`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkFinishTactic", boxed)]
pub fn mk_finish_tactic(
    m: &mut CoreM<'_>,
    seq: List<TSyntax>,
    extra_params: &LArray<TSyntax>,
) -> Res<TSyntax> {
    let (_, params, anchors, _) = collect_params_core(m, &seq);
    let mut all = params;
    all.extend(anchors);
    all.extend(
        extra_params
            .iter()
            .map(|p| Syntax::from_obj(p.clone().into_obj())),
    );
    let info = ref_info(m);
    let stx = node(
        &info,
        K_FINISH.get(),
        vec![
            atom(&info, "finish"),
            node(&info, K_NULL.get(), Vec::new()),
            node(&info, K_NULL.get(), vec![atom(&info, "only")]),
            brackets(&info, all),
        ],
    );
    Ok(TSyntax::from_obj(stx.into_obj()))
}

/// `mkGrindOnlyTactics.mkTac cfg params` (private): `grind cfg only [params]` (`grind cfg only`
/// without parameters).
fn mk_tac(m: &mut CoreM<'_>, cfg: &Syntax, params: Vec<Syntax>) -> TSyntax {
    let info = ref_info(m);
    let params_node = if params.is_empty() {
        node(&info, K_NULL.get(), Vec::new())
    } else {
        brackets(&info, params)
    };
    let stx = node(
        &info,
        K_GRIND.get(),
        vec![
            atom(&info, "grind"),
            cfg.clone(),
            node(&info, K_NULL.get(), vec![atom(&info, "only")]),
            params_node,
            node(&info, K_NULL.get(), Vec::new()),
        ],
    );
    TSyntax::from_obj(stx.into_obj())
}

/// `mkGrindOnlyTactics cfg seq extraParams ematchLimit`: no suggestion for a script with `sorry`;
/// else `grind only` with every parameter (none with `grind.debug.dropParams`), and a second one
/// without the anchors when there are anchors. If `seq` performs more than `ematchLimit` E-matching
/// rounds between case-splits, the suggestions set the `ematch` limit to that number.
pub fn mk_grind_only_tactics(
    m: &mut CoreM<'_>,
    cfg: TSyntax,
    seq: List<TSyntax>,
    extra_params: &LArray<TSyntax>,
    ematch_limit: &Nat,
) -> Res<LArray<TSyntax>> {
    let (has_sorry, params, anchors, max_rounds) = collect_params_core(m, &seq);
    if has_sorry {
        return Ok(LArray::new());
    }
    let opts = crate::env::core_m_ops::checked_options(m.ctx());
    let params = if crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::meta::tactic::grind::types::DROP_PARAMS.get(),
    ) {
        Vec::new()
    } else {
        params
    };
    let cfg = Syntax::from_obj(cfg.into_obj());
    let cfg = if Nat::small(max_rounds) > *ematch_limit {
        // `(ematch := maxRounds)` appended to the configuration's items.
        let info = ref_info(m);
        let id = slean_init::core_data::init::meta::defs::mk_ident(EMATCH.get().clone());
        let id = Syntax::from_obj(id.into_obj());
        let num = slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
            LString::new(&max_rounds.to_string()),
            SourceInfo::none(),
        );
        let item = node(
            &info,
            K_CONFIG_ITEM.get(),
            vec![node(
                &info,
                K_VAL_CONFIG_ITEM.get(),
                vec![
                    atom(&info, "("),
                    id,
                    atom(&info, ":="),
                    Syntax::from_obj(num.into_obj()),
                    atom(&info, ")"),
                ],
            )],
        );
        let items = arg(&cfg, 0);
        let mut its = args(&items);
        its.push(item);
        let items =
            slean_init::core_data::init::syntax::syntax_set_args(items, LArray::from_vec(its));
        slean_init::core_data::init::syntax::syntax_set_arg(cfg, &Nat::small(0), items)
    } else {
        cfg
    };
    let extra: Vec<Syntax> = extra_params
        .iter()
        .map(|p| Syntax::from_obj(p.clone().into_obj()))
        .collect();
    let mut all = params.clone();
    all.extend(anchors.iter().cloned());
    all.extend(extra.iter().cloned());
    let s1 = mk_tac(m, &cfg, all);
    if anchors.is_empty() {
        return Ok(LArray::from_vec(vec![s1]));
    }
    let mut without = params;
    without.extend(extra);
    let s2 = mk_tac(m, &cfg, without);
    Ok(LArray::from_vec(vec![s1, s2]))
}

/// `mkGrindOnlyTactics`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkGrindOnlyTactics", boxed)]
pub fn entry_mk_grind_only_tactics(
    m: &mut CoreM<'_>,
    cfg: TSyntax,
    seq: List<TSyntax>,
    extra_params: &LArray<TSyntax>,
    ematch_limit: &Nat,
) -> Res<LArray<TSyntax>> {
    mk_grind_only_tactics(m, cfg, seq, extra_params, ematch_limit)
}
