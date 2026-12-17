//! Port of `Lean.LibrarySuggestions.MePo` (`src/Lean/LibrarySuggestions/MePo.lean`): the MePo
//! premise selection algorithm (Meng and Paulson's relevance filtering), weighted by symbol rarity
//! or not.

use crate::core::rt::core_m::CoreOps as _;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::exception::Exception;
use lean_types::lean::library_suggestions::basic::{Config, Suggestion};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi};
use slean_rt::containers::{TreeMapExt as _, TreeSetExt as _};

type R<T> = Result<T, Exception>;
type NameSet = TreeSet<Name>;

fn cmp(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

/// `weightedScore weight relevant candidate`: the weight of the relevant symbols of the candidate
/// (summed in the set's order), against the count of its other symbols.
pub fn weighted_score_with(
    weight: &dyn Fn(&Name) -> f64,
    relevant: &NameSet,
    candidate: &NameSet,
) -> f64 {
    // `R := relevant ∩ S` (`S.foldl` keeps `S`'s order), `R' := (S \ R).size`.
    let r: Vec<Name> = candidate.foldl(Vec::new(), |mut v, n| {
        if relevant.contains(cmp, n) {
            v.push(n.clone());
        }
        v
    });
    let r_prime = (candidate.size() - r.len()) as f64;
    let m = r.iter().fold(0.0f64, |acc, n| acc + weight(n));
    m / (m + r_prime)
}

/// `Lean.LibrarySuggestions.MePo.weightedScore weight relevant candidate`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.MePo.0.Lean.LibrarySuggestions.MePo.weightedScore",
    boxed
)]
pub fn weighted_score(weight: Obj, relevant: TreeSet<Name>, candidate: TreeSet<Name>) -> f64 {
    let f = Closure::from_obj(weight);
    weighted_score_with(
        &|n| Boxed::<f64>::from_obj(f.apply1(n.clone().into_obj())).get(),
        &relevant,
        &candidate,
    )
}

/// `Nat.log2 n`.
fn log2(n: &Nat) -> u64 {
    let v = n.to_u64().unwrap_or(u64::MAX);
    if v == 0 {
        0
    } else {
        63 - v.leading_zeros() as u64
    }
}

/// `Lean.LibrarySuggestions.MePo.weightFunction n`: `1 + 2 / (log2 n + 1)`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.MePo.0.Lean.LibrarySuggestions.MePo.weightFunction",
    boxed
)]
pub fn weight_function(n: &Nat) -> f64 {
    1.0 + 2.0 / (log2(n) as f64 + 1.0)
}

/// `frequencyScore frequency relevant candidate`: weighted by the symbols' rarity.
fn frequency_score_with(
    frequency: &dyn Fn(&Name) -> Nat,
    relevant: &NameSet,
    candidate: &NameSet,
) -> f64 {
    weighted_score_with(&|n| weight_function(&frequency(n)), relevant, candidate)
}

/// `Lean.LibrarySuggestions.MePo.frequencyScore frequency relevant candidate`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.MePo.0.Lean.LibrarySuggestions.MePo.frequencyScore",
    boxed
)]
pub fn frequency_score(frequency: Obj, relevant: TreeSet<Name>, candidate: TreeSet<Name>) -> f64 {
    let f = Closure::from_obj(frequency);
    frequency_score_with(
        &|n| Nat::from_obj(f.apply1(n.clone().into_obj())),
        &relevant,
        &candidate,
    )
}

/// `Lean.LibrarySuggestions.MePo.unweightedScore relevant candidate`: every symbol weighs 1.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.MePo.0.Lean.LibrarySuggestions.MePo.unweightedScore",
    boxed
)]
pub fn unweighted_score(relevant: TreeSet<Name>, candidate: TreeSet<Name>) -> f64 {
    weighted_score_with(&|_| 1.0, &relevant, &candidate)
}

/// `Float.toString` (`lean_float_to_string`): `NaN`, `inf`, `-inf`, else `std::to_string`'s `%f`.
fn float_to_string(x: f64) -> String {
    if x.is_nan() {
        "NaN".to_string()
    } else if x.is_infinite() {
        if x > 0.0 { "inf" } else { "-inf" }.to_string()
    } else {
        format!("{x:.6}")
    }
}

fn float_msg(x: f64) -> crate::core::rt::message::MessageData {
    crate::core::rt::message::of_text(&float_to_string(x))
}

/// The `mepo` trace class.
fn trace_class() -> Name {
    crate::data::vocab::closed::mk_name("mepo")
}

/// `mepo initialRelevant score accept maxSuggestions p c`: the candidates whose score against
/// the relevant set reaches the threshold `p`, accepted round by round (each round best first,
/// its symbols then relevant), the threshold raised by `(1 - p) / c` each round.
fn mepo_core(
    c: &mut CoreM<'_>,
    initial_relevant: NameSet,
    score: &dyn Fn(&NameSet, &NameSet) -> R<f64>,
    accept: &mut dyn FnMut(&mut CoreM<'_>, &ConstantInfo) -> R<bool>,
    max_suggestions: usize,
    p: f64,
    cc: f64,
) -> R<Vec<Suggestion>> {
    use crate::core::rt::message::{MessageData, of_list, of_name, of_str};
    let env = c.env();
    let mut p = p;
    let mut candidates: Vec<(Name, NameSet)> = Vec::new();
    let mut relevant = initial_relevant;
    let mut accepted: Vec<Suggestion> = Vec::new();
    // `for (n, ci) in env.constants`: `map₁`, then `map₂` (v4.36's `SMap` and v4.37's `ConstMap`, whose
    // `map₁` holds the imported constants in tries).
    let constants = crate::env::environment::constants(env.clone());
    let all: Vec<(Name, ConstantInfo)> = {
        use slean_rt::containers::const_map::ConstMapExt as _;
        constants.fold(Vec::new(), |mut v, n, ci| {
            v.push((n.clone(), ci.clone()));
            v
        })
    };
    for (n, ci) in all {
        if accept(c, &ci)? {
            let ty = crate::data::vocab::declaration::ci_type(&ci);
            candidates.push((
                n,
                crate::data::util::fold_consts::get_used_constants_as_set(ty),
            ));
        }
    }
    let cls = trace_class();
    while !candidates.is_empty() && accepted.len() < max_suggestions {
        if crate::core::rt::trace::is_tracing_enabled_for(c, &cls) {
            let msg = MessageData::compose(
                MessageData::compose(
                    of_str("Considering candidates with threshold "),
                    float_msg(p),
                ),
                of_str("."),
            );
            crate::core::rt::trace::add_trace(c, &cls, msg)?;
            let names = relevant.foldl(Vec::new(), |mut v, n| {
                v.push(of_name(n));
                v
            });
            let msg = MessageData::compose(
                MessageData::compose(
                    of_str("Current relevant set: "),
                    of_list(lean_types::List::from_vec(names)),
                ),
                of_str("."),
            );
            crate::core::rt::trace::add_trace(c, &cls, msg)?;
        }
        let mut new_accepted: Vec<(Name, NameSet, f64)> = Vec::new();
        let mut rest: Vec<(Name, NameSet, f64)> = Vec::new();
        for (n, cs) in candidates {
            let s = score(&relevant, &cs)?;
            if p <= s {
                new_accepted.push((n, cs, s));
            } else {
                rest.push((n, cs, s));
            }
        }
        if new_accepted.is_empty() {
            return Ok(accepted);
        }
        if crate::core::rt::trace::is_tracing_enabled_for(c, &cls) {
            // `(n, s)` as `toMessageData (α × β)`: `.paren (n ++ "," ++ Format.line ++ s)`.
            let items: Vec<MessageData> = new_accepted
                .iter()
                .map(|(n, _, s)| {
                    let inner = MessageData::compose(
                        MessageData::compose(
                            MessageData::compose(of_name(n), of_str(",")),
                            crate::core::rt::message::of_format(
                                lean_types::init::data::format::basic::Format::line(),
                            ),
                        ),
                        float_msg(*s),
                    );
                    crate::data::vocab::message::message_paren(inner)
                })
                .collect();
            let msg = MessageData::compose(
                of_str("Accepted "),
                of_list(lean_types::List::from_vec(items)),
            );
            let msg = MessageData::compose(msg, of_str("."));
            crate::core::rt::trace::add_trace(c, &cls, msg)?;
        }
        // Each round's acceptances best first; earlier rounds rank first.
        crate::server::support::qsort(
            &mut new_accepted,
            &mut |a: &(Name, NameSet, f64), b: &(Name, NameSet, f64)| a.2 > b.2,
        );
        for (n, _, s) in &new_accepted {
            accepted.push(Suggestion::mk(n.clone(), *s, lean_types::Option::none()));
        }
        candidates = rest.into_iter().map(|(n, cs, _)| (n, cs)).collect();
        for (_, ns, _) in new_accepted {
            relevant = crate::data::data::name_map::basic::name_set_append(relevant, ns);
        }
        p += (1.0 - p) / cc;
    }
    Ok(accepted)
}

/// `Lean.LibrarySuggestions.MePo.mepo initialRelevant score accept maxSuggestions p c`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.MePo.0.Lean.LibrarySuggestions.MePo.mepo",
    boxed
)]
pub fn mepo(
    c: &mut CoreM<'_>,
    initial_relevant: TreeSet<Name>,
    score: Obj,
    accept: Obj,
    max_suggestions: &Nat,
    p: f64,
    cc: f64,
) -> R<LArray<Suggestion>> {
    let score = Closure::from_obj(score);
    let accept = Closure::from_obj(accept);
    let max = max_suggestions.to_u64().map_or(usize::MAX, |v| v as usize);
    let r = mepo_core(
        c,
        initial_relevant,
        &|r, s| {
            Ok(
                Boxed::<f64>::from_obj(score.apply2(r.clone().into_obj(), s.clone().into_obj()))
                    .get(),
            )
        },
        &mut |c, ci| {
            let b = accept
                .clone()
                .call(c, vec![ci.clone().into_obj()])
                .map_err(Exception::from_obj)?;
            Ok(b.unbox() == Some(1))
        },
        max,
        p,
        cc,
    )?;
    Ok(LArray::from_vec(r))
}

/// `Lean.LibrarySuggestions.mepoSelector useRarity p c g config`: MePo from the goal's relevant
/// constants, weighted by rarity when `useRarity`, accepting the theorems that are not denied.
#[lean_obj::lean_export("Lean.LibrarySuggestions.mepoSelector", boxed)]
pub fn mepo_selector(
    m: &mut MetaM<'_>,
    use_rarity: bool,
    p: f64,
    cc: f64,
    g: lean_types::lean::expr::MVarId,
    config: Config,
) -> R<LArray<Suggestion>> {
    use crate::meta::basic::MetaOps as _;
    let constants = super::basic::mvar_id_get_relevant_constants(m, g)?;
    let env = m.env();
    let frequency: Option<TreeMap<Name, Nat>> = if use_rarity {
        Some(super::symbol_frequency::symbol_frequency_map(m.core_mut())?)
    } else {
        None
    };
    let score = |r: &NameSet, s: &NameSet| -> R<f64> {
        Ok(match &frequency {
            Some(f) => frequency_score_with(
                &|n| f.get(cmp, n).cloned().unwrap_or_else(|| Nat::small(0)),
                r,
                s,
            ),
            None => weighted_score_with(&|_| 1.0, r, s),
        })
    };
    let mut accept = |_: &mut CoreM<'_>, ci: &ConstantInfo| -> R<bool> {
        let name = crate::data::vocab::declaration::ci_name(ci);
        Ok(
            !super::basic::is_denied_premise(env.clone(), name.clone(), false)
                && crate::core::original_const_kind::was_originally_theorem(env.clone(), name),
        )
    };
    let max = config
        .max_suggestions()
        .to_u64()
        .map_or(usize::MAX, |v| v as usize);
    let mut suggestions = mepo_core(m.core_mut(), constants, &score, &mut accept, max, p, cc)?;
    suggestions.truncate(max);
    Ok(LArray::from_vec(suggestions))
}
