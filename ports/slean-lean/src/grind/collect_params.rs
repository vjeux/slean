//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/CollectParams.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the parameters of a generated `grind` tactic script, for
//! the single-shot `finish only [...]` and the top-level `grind only [...]` suggestions. The
//! syntax patterns are checked as Lean's compiled quotation patterns check them.
//!
//! Safe code over CoreM and lean-types syntax views.

use crate::grind::handles::Res;
use lean_obj::{LArray, LString, Nat};
use lean_types::List;
use lean_types::init::prelude::{Name, SourceInfo, Syntax, SyntaxApi, SyntaxView, TSyntax};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

crate::name! {
    K_SORRY = "Lean.Parser.Tactic.Grind.sorry",
    K_NEXT = "Lean.Parser.Tactic.Grind.next",
    K_SEQ = "Lean.Parser.Tactic.Grind.grindSeq",
    K_SEQ1 = "Lean.Parser.Tactic.Grind.grindSeq1Indented",
    K_STEP = "Lean.Parser.Tactic.Grind.grindStep",
    K_CASES = "Lean.Parser.Tactic.Grind.cases",
    K_USE = "Lean.Parser.Tactic.Grind.use",
    K_INSTANTIATE = "Lean.Parser.Tactic.Grind.instantiate",
    K_THM = "Lean.Parser.Tactic.Grind.thm",
    K_ANCHOR = "Lean.Parser.Tactic.anchor",
    K_GRIND_LEMMA = "Lean.Parser.Tactic.grindLemma",
    K_GRIND_LEMMA_MIN = "Lean.Parser.Tactic.grindLemmaMin",
    K_GRIND_PARAM = "Lean.Parser.Tactic.grindParam",
    K_FINISH = "Lean.Parser.Tactic.Grind.finish",
    K_GRIND = "Lean.Parser.Tactic.grind",
    K_NUM = "num",
    K_NULL = "null",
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

/// The steps of `seq` (a `grindSeq` of indented steps), each step's tactic collected; a step that
/// is not `tac` or `tac | filter` ends the collection (`return ()` in Lean's loop).
fn collect_seq(m: &mut CoreM<'_>, s: &mut State, seq: &Syntax) {
    if !kind(seq, K_SEQ.get()) {
        return;
    }
    let s1 = arg(seq, 0);
    if !kind(&s1, K_SEQ1.get()) {
        return;
    }
    for step in sep_elems(args(&arg(&s1, 0))) {
        if !kind(&step, K_STEP.get()) {
            return;
        }
        let tac = arg(&step, 0);
        let filter = arg(&step, 1);
        if !is_none(&filter) && !(null_with(&filter, 2) && null_with(&arg(&filter, 1), 1)) {
            return;
        }
        collect(m, s, &tac);
    }
}

/// `Collector.collect tac`.
fn collect(m: &mut CoreM<'_>, s: &mut State, tac: &Syntax) {
    let mut tac = tac.clone();
    loop {
        if kind(&tac, K_SORRY.get()) {
            s.has_sorry = true;
        } else if kind(&tac, K_NEXT.get()) {
            if null_with(&arg(&tac, 1), 0) {
                collect_seq(m, s, &arg(&tac, 3));
            }
        } else if kind(&tac, &k_grind_ns("grind·_")) {
            collect_seq(m, s, &arg(&tac, 1));
        } else if kind(&tac, &k_grind_ns("grind_<;>_")) {
            collect(m, s, &arg(&tac, 0));
            tac = arg(&tac, 2);
            continue;
        } else if kind(&tac, K_CASES.get()) {
            let r = arg(&tac, 1);
            if kind(&r, &k_grind_ns("grind_ref_")) {
                let a = arg(&r, 0);
                if kind(&a, K_ANCHOR.get()) {
                    push_anchor(s, a);
                }
            } else if kind(&r, &k_grind_ns("grind_ref__/__")) {
                let a = arg(&r, 0);
                if kind(&a, K_ANCHOR.get()) && kind(&arg(&r, 2), K_NUM.get()) {
                    push_anchor(s, a);
                }
            }
        } else if kind(&tac, K_USE.get()) {
            collect_instantiate_params(m, s, args(&arg(&tac, 2)));
        } else if kind(&tac, K_INSTANTIATE.get()) {
            let only = arg(&tac, 1);
            let approx = arg(&tac, 2);
            let params = arg(&tac, 3);
            if (is_none(&only) || null_with(&only, 1))
                && (is_none(&approx) || null_with(&approx, 1))
                && !is_none(&params)
                && null_with(&params, 3)
            {
                collect_instantiate_params(m, s, args(&arg(&params, 1)));
            }
        }
        return;
    }
}

/// `collectParamsCore seq` (private): whether the script has a `sorry`, its parameters and its
/// anchors as parameters.
fn collect_params_core(m: &mut CoreM<'_>, seq: &List<TSyntax>) -> (bool, Vec<Syntax>, Vec<Syntax>) {
    let mut s = State::default();
    for tac in seq.iter() {
        collect(m, &mut s, &Syntax::from_obj(tac.clone().into_obj()));
    }
    let anchors = s
        .anchors
        .into_iter()
        .map(|a| {
            let info = ref_info(m);
            node(&info, K_GRIND_PARAM.get(), vec![a])
        })
        .collect();
    (s.has_sorry, s.params, anchors)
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
    let (_, params, anchors) = collect_params_core(m, &seq);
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

/// `mkGrindOnlyTactics cfg seq extraParams`: no suggestion for a script with `sorry`; else `grind
/// only` with every parameter, and a second one without the anchors when there are anchors.
#[lean_obj::lean_export("Lean.Meta.Grind.mkGrindOnlyTactics", boxed)]
pub fn mk_grind_only_tactics(
    m: &mut CoreM<'_>,
    cfg: TSyntax,
    seq: List<TSyntax>,
    extra_params: &LArray<TSyntax>,
) -> Res<LArray<TSyntax>> {
    let (has_sorry, params, anchors) = collect_params_core(m, &seq);
    if has_sorry {
        return Ok(LArray::new());
    }
    let cfg = Syntax::from_obj(cfg.into_obj());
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
