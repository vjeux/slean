//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Split.lean`, the tactic scripts of case
//! splits (`isCompressibleSeq`, `mkAndThenSeq`, `mkCasesAndThen`, `isCompressibleAlts`,
//! `isSorryAlt`, `mkCasesResultSeq`): quotations built as they elaborate and quotation patterns as
//! the compiled matches check them (kinds and atoms from the compiled closed constants; atoms at
//! `SourceInfo.fromRef ref false`).
//!
//! Safe code over lean-types views; entries from export!.

use crate::grind::handles::Res;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::{Name, SourceInfo, Syntax, SyntaxApi, TSyntax};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

crate::name! {
    K_NEXT = "Lean.Parser.Tactic.Grind.next",
    K_GRIND_SEQ = "Lean.Parser.Tactic.Grind.grindSeq",
    K_DONE = "Lean.Parser.Tactic.Grind.done",
    K_SORRY = "Lean.Parser.Tactic.Grind.sorry",
    K_GRIND_NS = "Lean.Parser.Tactic.Grind",
}

fn k_dot() -> Name {
    Name::str(K_GRIND_NS.get().clone(), lean_obj::LString::new("grind·_"))
}

fn k_and_then() -> Name {
    Name::str(
        K_GRIND_NS.get().clone(),
        lean_obj::LString::new("grind_<;>_"),
    )
}

fn raw(t: &TSyntax) -> Syntax {
    Syntax::from_obj(t.obj().clone())
}

fn of_kind(s: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), k)
}

fn arg(s: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(s, &Nat::small(i))
}

fn ref_info(m: &mut CoreM<'_>) -> SourceInfo {
    let r = crate::core::rt::core_m::CoreOps::ref_(m);
    slean_init::core_data::init::prelude::source_info_from_ref(&r, false)
}

fn quoted(info: &SourceInfo, kind: &Name, args: Vec<Syntax>) -> TSyntax {
    TSyntax::from_obj(Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args)).into_obj())
}

fn atom(info: &SourceInfo, s: &str) -> Syntax {
    Syntax::atom(info.clone(), lean_obj::LString::new(s))
}

/// `isCompressibleSeq seq` (private): no `next … => …` or `· …` step.
pub fn is_compressible_seq(seq: &List<TSyntax>) -> bool {
    seq.iter().all(|t| {
        let s = raw(t);
        if of_kind(&s, K_NEXT.get()) {
            !of_kind(&arg(&s, 3), K_GRIND_SEQ.get())
        } else if of_kind(&s, &k_dot()) {
            !of_kind(&arg(&s, 1), K_GRIND_SEQ.get())
        } else {
            true
        }
    })
}

/// `mkAndThenSeq seq` (private): `t₁ <;> … <;> tₙ` (`done` for an empty `seq`).
pub fn mk_and_then_seq(m: &mut CoreM<'_>, seq: &[TSyntax]) -> TSyntax {
    match seq {
        [] => {
            let info = ref_info(m);
            quoted(&info, K_DONE.get(), vec![atom(&info, "done")])
        }
        [tac] => tac.clone(),
        [tac, rest @ ..] => {
            let rest = mk_and_then_seq(m, rest);
            let info = ref_info(m);
            quoted(
                &info,
                &k_and_then(),
                vec![raw(tac), atom(&info, "<;>"), raw(&rest)],
            )
        }
    }
}

/// `mkCasesAndThen cases seq` (private): `cases <;> (t₁ <;> …)`, or `cases` for an empty `seq`.
pub fn mk_cases_and_then(m: &mut CoreM<'_>, cases: TSyntax, seq: &[TSyntax]) -> TSyntax {
    if seq.is_empty() {
        return cases;
    }
    let rest = mk_and_then_seq(m, seq);
    let info = ref_info(m);
    quoted(
        &info,
        &k_and_then(),
        vec![raw(&cases), atom(&info, "<;>"), raw(&rest)],
    )
}

fn seq_eq(a: &List<TSyntax>, b: &List<TSyntax>) -> bool {
    let (a, b): (Vec<&TSyntax>, Vec<&TSyntax>) = (a.iter().collect(), b.iter().collect());
    a.len() == b.len()
        && a.iter().zip(b.iter()).all(|(x, y)| {
            slean_init::core_data::init::meta::defs::syntax_struct_eq(&raw(x), &raw(y))
        })
}

/// `isCompressibleAlts alts` (private): every alternative is the first, which is compressible.
pub fn is_compressible_alts(alts: &LArray<List<TSyntax>>) -> bool {
    match alts.get(0) {
        Some(alt) => is_compressible_seq(alt) && alts.iter().all(|a| seq_eq(a, alt)),
        None => true,
    }
}

/// `isSorryAlt alt`: the alternative is the single step `sorry`.
pub fn is_sorry_alt(alt: &List<TSyntax>) -> bool {
    let v: Vec<&TSyntax> = alt.iter().collect();
    v.len() == 1 && of_kind(&raw(v[0]), K_SORRY.get())
}

/// `mkCasesResultSeq cases alts compress` (private): the script of a case split whose
/// alternatives' scripts are `alts`.
pub fn mk_cases_result_seq(
    m: &mut CoreM<'_>,
    cases: TSyntax,
    alts: &LArray<List<TSyntax>>,
    compress: bool,
) -> List<TSyntax> {
    if compress && is_compressible_alts(alts) {
        return match alts.get(0) {
            Some(first) => {
                if is_sorry_alt(first) {
                    first.clone()
                } else {
                    let v: Vec<TSyntax> = first.iter().cloned().collect();
                    List::from_vec(vec![mk_cases_and_then(m, cases, &v)])
                }
            }
            None => List::from_vec(vec![cases]),
        };
    }
    let seq: Vec<TSyntax> = if alts.len() == 1 {
        alts.get(0)
            .map(|a| a.iter().cloned().collect())
            .unwrap_or_default()
    } else {
        alts.iter()
            .map(|s| crate::grind::action::mk_grind_next(m, s.clone()))
            .collect()
    };
    let mut out = vec![cases];
    out.extend(seq);
    List::from_vec(out)
}

// C entry signatures.

/// `isCompressibleSeq`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Split.0.Lean.Meta.Grind.Action.isCompressibleSeq",
    boxed
)]
pub fn entry_is_compressible_seq(seq: List<TSyntax>) -> bool {
    is_compressible_seq(&seq)
}

/// `mkAndThenSeq`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Split.0.Lean.Meta.Grind.Action.mkAndThenSeq", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_mk_and_then_seq(m: &mut CoreM<'_>, seq: List<TSyntax>) -> Res<TSyntax> {
    let v: Vec<TSyntax> = seq.iter().cloned().collect();
    Ok(mk_and_then_seq(m, &v))
}

/// `mkCasesAndThen`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Split.0.Lean.Meta.Grind.Action.mkCasesAndThen", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed)]
pub fn entry_mk_cases_and_then(
    m: &mut CoreM<'_>,
    cases: TSyntax,
    seq: List<TSyntax>,
) -> Res<TSyntax> {
    let v: Vec<TSyntax> = seq.iter().cloned().collect();
    Ok(mk_cases_and_then(m, cases, &v))
}

/// `isCompressibleAlts`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Split.0.Lean.Meta.Grind.Action.isCompressibleAlts",
    boxed
)]
pub fn entry_is_compressible_alts(alts: &LArray<List<TSyntax>>) -> bool {
    is_compressible_alts(alts)
}

/// `isSorryAlt`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.isSorryAlt", boxed)]
pub fn entry_is_sorry_alt(alt: List<TSyntax>) -> bool {
    is_sorry_alt(&alt)
}

/// `mkCasesResultSeq`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Split.0.Lean.Meta.Grind.Action.mkCasesResultSeq",
    boxed
)]
pub fn entry_mk_cases_result_seq(
    m: &mut CoreM<'_>,
    cases: TSyntax,
    alts: LArray<List<TSyntax>>,
    compress: bool,
) -> Res<List<TSyntax>> {
    Ok(mk_cases_result_seq(m, cases, &alts, compress))
}
