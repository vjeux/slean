//! Port of `Lean.LibrarySuggestions.SineQuaNon` (`src/Lean/LibrarySuggestions/SineQuaNon.lean`): the
//! "Sine Qua Non" premise selection algorithm (Hodor and Voronkov): each imported theorem is
//! triggered by its approximately least frequent symbols; the trigger index is built on first use
//! (outside the heartbeat budget) and cached for the process, its cache an `IO.Ref` made here.

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::exception::Exception;
use lean_types::lean::library_suggestions::basic::{Config, Suggestion};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt as _;
use slean_rt::containers::tree_map::raw;
use std::cmp::Ordering;
use std::collections::BTreeSet;

type R<T> = Result<T, Exception>;
type NameSet = TreeSet<Name>;

fn quick(a: &Name, b: &Name) -> Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}
fn quick_obj(a: &Obj, b: &Obj) -> Ordering {
    quick(Name::cast_ref(a), Name::cast_ref(b))
}

/// `triggerDenyListExt.getState env`: the constants never used as triggers.
fn trigger_deny_list(env: &lean_types::lean::environment::LeanEnvironment) -> NameSet {
    let ext =
        crate::lean_globals::lean::library_suggestions::sine_qua_non::TRIGGER_DENY_LIST_EXT.get();
    Value::from_obj(super::basic::simple_ext_state(ext, env))
}

/// `triggersOf frequency denyList consts maxTolerance`: the constants not on the deny list whose
/// (nonzero) frequency is within `maxTolerance` of the least frequent one's, with their frequency
/// relative to it.
fn triggers_of_with(
    frequency: &dyn Fn(&Name) -> Nat,
    deny_list: &NameSet,
    consts: &[Name],
    max_tolerance: f64,
) -> Vec<(Name, f64)> {
    let frequencies: Vec<(Name, f64)> = consts
        .iter()
        .filter_map(|n| {
            if deny_list.contains(quick, n) {
                return None;
            }
            let f = frequency(n);
            if f.is_zero() {
                None
            } else {
                Some((n.clone(), nat_to_float(&f)))
            }
        })
        .collect();
    let Some(first) = frequencies.first() else {
        return vec![];
    };
    // `min` on floats (`minOfLe`).
    let min_frequency = frequencies
        .iter()
        .fold(first.1, |acc, (_, f)| if acc <= *f { acc } else { *f });
    frequencies
        .into_iter()
        .filter_map(|(n, f)| {
            if f <= min_frequency * max_tolerance {
                Some((n, f / min_frequency))
            } else {
                None
            }
        })
        .collect()
}

/// `Nat.toFloat`.
fn nat_to_float(n: &Nat) -> f64 {
    match n.to_u64() {
        Some(v) => v as f64,
        None => n.to_string().parse::<f64>().unwrap_or(f64::INFINITY),
    }
}

fn pairs_array(v: Vec<(Name, f64)>) -> LArray<lean_types::Prod<Name, lean_types::Boxed<f64>>> {
    LArray::from_vec(
        v.into_iter()
            .map(|(n, f)| lean_types::Prod::new(n, lean_types::Boxed::<f64>::new(f)))
            .collect(),
    )
}

/// `Lean.LibrarySuggestions.SineQuaNon.triggersOf frequency denyList consts maxTolerance`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.triggersOf",
    boxed
)]
pub fn triggers_of(
    frequency: Obj,
    deny_list: &TreeSet<Name>,
    consts: &LArray<Name>,
    max_tolerance: f64,
) -> LArray<lean_types::Prod<Name, lean_types::Boxed<f64>>> {
    let f = lean_obj::closure::Closure::from_obj(frequency);
    let consts: Vec<Name> = consts.iter().cloned().collect();
    pairs_array(triggers_of_with(
        &|n| Nat::from_obj(f.apply1(n.clone().into_obj())),
        deny_list,
        &consts,
        max_tolerance,
    ))
}

/// `Lean.LibrarySuggestions.SineQuaNon.triggerSymbolsUsing frequency denyList ci maxTolerance`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.triggerSymbolsUsing",
    boxed
)]
pub fn trigger_symbols_using(
    m: &mut MetaM<'_>,
    frequency: Obj,
    deny_list: &TreeSet<Name>,
    ci: &ConstantInfo,
    max_tolerance: f64,
) -> R<LArray<lean_types::Prod<Name, lean_types::Boxed<f64>>>> {
    let consts = super::basic::relevant_constants(m, crate::data::vocab::declaration::ci_type(ci))?;
    Ok(triggers_of(frequency, deny_list, &consts, max_tolerance))
}

fn frequency_lookup(
    map: &lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Nat>,
) -> impl Fn(&Name) -> Nat + '_ {
    use slean_rt::containers::TreeMapExt as _;
    move |n| map.get(quick, n).cloned().unwrap_or_else(|| Nat::small(0))
}

/// `Lean.LibrarySuggestions.SineQuaNon.triggerSymbols ci maxTolerance`: `ci`'s triggers, from the
/// library's symbol frequencies.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.triggerSymbols",
    boxed
)]
pub fn trigger_symbols(
    m: &mut MetaM<'_>,
    ci: &ConstantInfo,
    max_tolerance: f64,
) -> R<LArray<lean_types::Prod<Name, lean_types::Boxed<f64>>>> {
    use crate::meta::basic::MetaOps as _;
    let frequency = super::symbol_frequency::symbol_frequency_map(m.core_mut())?;
    let deny_list = trigger_deny_list(&m.env());
    let consts: Vec<Name> =
        super::basic::relevant_constants(m, crate::data::vocab::declaration::ci_type(ci))?
            .iter()
            .cloned()
            .collect();
    Ok(pairs_array(triggers_of_with(
        &frequency_lookup(&frequency),
        &deny_list,
        &consts,
        max_tolerance,
    )))
}

type TriggerMap = Obj; // `NameMap (List (Name × Float))`

/// `Lean.LibrarySuggestions.SineQuaNon.prepareTriggers maxTolerance`: the theorems each symbol
/// triggers, by tolerance (equal tolerances: later in `env.constants.map₁`'s order first).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.prepareTriggers",
    boxed
)]
pub fn prepare_triggers(c: &mut CoreM<'_>, max_tolerance: f64) -> R<TriggerMap> {
    use crate::core::rt::core_m::CoreOps as _;
    let consts = super::symbol_frequency::imported_relevant_constants(c)?;
    let frequency = super::symbol_frequency::symbol_frequency_map(c)?;
    let deny_list = trigger_deny_list(&c.env());
    let lookup = frequency_lookup(&frequency);
    // `buckets : NameMap (Array (Nat × Name × Float))`.
    let mut buckets: Obj = raw::empty();
    let mut entries: Vec<Vec<(usize, Name, f64)>> = Vec::new();
    for (i, p) in consts.iter().enumerate() {
        let relevant: Vec<Name> = p.snd().iter().cloned().collect();
        for (trigger, tolerance) in triggers_of_with(&lookup, &deny_list, &relevant, max_tolerance)
        {
            // `buckets.alter trigger fun entries? => some ((entries?.getD #[]).push (i, name, tolerance))`.
            let k = trigger.clone().into_obj();
            let idx = match raw::get_entry(&quick_obj, &buckets, &k) {
                Some((_, v)) => v.unbox().expect("a bucket index"),
                None => {
                    entries.push(Vec::new());
                    let idx = entries.len() - 1;
                    buckets = raw::insert(&quick_obj, buckets, k, Obj::boxed(idx));
                    idx
                }
            };
            entries[idx].push((i, p.fst().clone(), tolerance));
        }
    }
    let mut map: Obj = raw::empty();
    let buckets_in_order: Vec<(Obj, usize)> = raw::foldl(&buckets, Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.unbox().expect("a bucket index")));
        v
    });
    for (trigger, idx) in buckets_in_order {
        let mut sorted = std::mem::take(&mut entries[idx]);
        crate::server::support::qsort(
            &mut sorted,
            &mut |a: &(usize, Name, f64), b: &(usize, Name, f64)| {
                a.2 < b.2 || (a.2 == b.2 && a.0 > b.0)
            },
        );
        let list = lean_types::List::from_vec(
            sorted
                .into_iter()
                .map(|(_, n, t)| {
                    lean_types::Prod::<Name, lean_types::Boxed<f64>>::new(
                        n,
                        lean_types::Boxed::<f64>::new(t),
                    )
                })
                .collect(),
        );
        map = raw::insert(&quick_obj, map, trigger, list.into_obj());
    }
    Ok(map)
}

/// `Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTriggerMap`: the imported constants' triggers,
/// computed and cached on first use.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTriggerMap",
    boxed
)]
pub fn sine_qua_non_trigger_map(c: &mut CoreM<'_>) -> R<TriggerMap> {
    super::symbol_frequency::get_or_compute(
        c,
        crate::lean_globals::lean::library_suggestions::sine_qua_non::SINE_QUA_NON_TRIGGERS_REF
            .get(),
        &|c| super::symbol_frequency::with_uncounted_heartbeats(c, |c| prepare_triggers(c, 3.0)),
    )
}

fn theorems_of(map: &Obj, trigger: &Name) -> Vec<(Name, f64)> {
    match raw::get_entry(&quick_obj, map, trigger.as_obj()) {
        Some((_, v)) => {
            lean_types::List::<lean_types::Prod<Name, lean_types::Boxed<f64>>>::cast_ref(v)
                .iter()
                .map(|p| (p.fst().clone(), p.snd().get()))
                .collect()
        }
        None => vec![],
    }
}

/// `Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTheorems trigger`: the theorems `trigger`
/// triggers, with their tolerances.
#[lean_obj::lean_export("Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTheorems", boxed)]
pub fn sine_qua_non_theorems(
    c: &mut CoreM<'_>,
    trigger: &Name,
) -> R<lean_types::List<lean_types::Prod<Name, lean_types::Boxed<f64>>>> {
    let map = sine_qua_non_trigger_map(c)?;
    Ok(lean_types::List::from_vec(
        theorems_of(&map, trigger)
            .into_iter()
            .map(|(n, f)| lean_types::Prod::new(n, lean_types::Boxed::<f64>::new(f)))
            .collect(),
    ))
}

/// `Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTriggersFor decl`: the triggers of `decl`, with its
/// tolerance under each.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTriggersFor",
    boxed
)]
pub fn sine_qua_non_triggers_for(
    c: &mut CoreM<'_>,
    decl: &Name,
) -> R<lean_types::List<lean_types::Prod<Name, lean_types::Boxed<f64>>>> {
    let map = sine_qua_non_trigger_map(c)?;
    let entries: Vec<(Obj, Obj)> = raw::foldl(&map, Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    let out: Vec<lean_types::Prod<Name, lean_types::Boxed<f64>>> = entries
        .into_iter()
        .filter_map(|(t, v)| {
            lean_types::List::<lean_types::Prod<Name, lean_types::Boxed<f64>>>::from_obj(v)
                .iter()
                .find(|p| slean_rt::containers::name::cmp(p.fst(), decl) == Ordering::Equal)
                .map(|p| lean_types::Prod::new(Name::from_obj(t.clone()), p.snd().clone()))
        })
        .collect();
    Ok(lean_types::List::from_vec(out))
}

/// `Lean.LibrarySuggestions.SineQuaNon.frequencyScore n frequencyWeight`: `1 + w * log2 (f + 1)`.
#[lean_obj::lean_export("_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.frequencyScore", boxed, red_arg(x0 borrowed, x1, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn frequency_score(m: &mut MetaM<'_>, n: &Name, frequency_weight: f64) -> R<f64> {
    use crate::meta::basic::MetaOps as _;
    let f = super::symbol_frequency::symbol_frequency(m.core_mut(), n)?;
    Ok(1.0 + frequency_weight * nat_to_float(&f.add(&Nat::small(1))).log2())
}

/// An element of `Std.TreeSet (Float × Name) compare` under the module's local `Ord (Float × Name)`:
/// by the float, then `Name.cmp`.
#[derive(Clone)]
struct Key(f64, Name);
impl PartialEq for Key {
    fn eq(&self, o: &Self) -> bool {
        self.cmp(o) == Ordering::Equal
    }
}
impl Eq for Key {}
impl PartialOrd for Key {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Key {
    fn cmp(&self, o: &Self) -> Ordering {
        if self.0 < o.0 {
            Ordering::Less
        } else if self.0 > o.0 {
            Ordering::Greater
        } else {
            slean_rt::containers::name::cmp(&self.1, &o.1)
        }
    }
}

fn trace_class() -> Name {
    crate::data::vocab::closed::mk_name("sineQuaNon")
}

/// `toMessageData (a, b)`: `.paren (a ++ "," ++ Format.line ++ b)`.
fn pair_msg(
    a: crate::core::rt::message::MessageData,
    b: crate::core::rt::message::MessageData,
) -> crate::core::rt::message::MessageData {
    use crate::core::rt::message::{MessageData, of_format, of_str};
    let inner = MessageData::compose(
        MessageData::compose(
            MessageData::compose(a, of_str(",")),
            of_format(lean_types::init::data::format::basic::Format::line()),
        ),
        b,
    );
    crate::data::vocab::message::message_paren(inner)
}

fn float_msg(x: f64) -> crate::core::rt::message::MessageData {
    let s = if x.is_nan() {
        "NaN".to_string()
    } else if x.is_infinite() {
        if x > 0.0 { "inf" } else { "-inf" }.to_string()
    } else {
        format!("{x:.6}")
    };
    crate::core::rt::message::of_text(&s)
}

/// `Lean.LibrarySuggestions.SineQuaNon.sineQuaNon names maxSuggestions depthFactor frequencyWeight`:
/// theorems by priority `depthFactor ^ (trigger depth) * Π tolerances`, triggers expanded from the
/// accepted theorems' relevant constants.
#[lean_obj::lean_export("Lean.LibrarySuggestions.SineQuaNon.sineQuaNon", boxed)]
pub fn sine_qua_non(
    m: &mut MetaM<'_>,
    names: TreeSet<Name>,
    max_suggestions: &Nat,
    depth_factor: f64,
    frequency_weight: f64,
) -> R<LArray<Suggestion>> {
    use crate::meta::basic::MetaOps as _;
    let deny_list = trigger_deny_list(&m.env());
    // `names \ denyList`.
    let targets = deny_list.foldl(names, |s, n| s.erase(quick, n));
    let mut queue = BTreeSet::new();
    let target_list: Vec<Name> = targets.foldl(Vec::new(), |mut v, n| {
        v.push(n.clone());
        v
    });
    for n in &target_list {
        // `frequencyScore n` at its default weight.
        let f = frequency_score(m, n, 0.01)?;
        queue.insert(Key(f, n.clone()));
    }
    let max = max_suggestions.to_u64().map_or(usize::MAX, |v| v as usize);
    let r = go(
        m,
        &deny_list,
        max,
        depth_factor,
        frequency_weight,
        targets,
        queue,
        Vec::new(),
        BTreeSet::new(),
    )?;
    Ok(LArray::from_vec(
        r.into_iter()
            .map(|(n, f)| Suggestion::mk(n, 1.0 / f, lean_types::Option::none()))
            .collect(),
    ))
}

/// `sineQuaNon.go denyList pastTriggers triggerQueue acceptedTheorems queuedTheorems`.
#[allow(clippy::too_many_arguments)]
fn go(
    m: &mut MetaM<'_>,
    deny_list: &NameSet,
    max: usize,
    depth_factor: f64,
    frequency_weight: f64,
    mut past_triggers: NameSet,
    mut trigger_queue: BTreeSet<Key>,
    mut accepted: Vec<(Name, f64)>,
    mut queued: BTreeSet<Key>,
) -> R<Vec<(Name, f64)>> {
    use crate::core::rt::message::{MessageData, of_list, of_name, of_str};
    use crate::meta::basic::MetaOps as _;
    loop {
        if accepted.len() >= max {
            return Ok(accepted);
        }
        if let Some(Key(tf, t)) = trigger_queue.first().cloned() {
            let take = match queued.first() {
                None => true,
                Some(Key(qf, _)) => tf < *qf,
            };
            if take {
                let cls = trace_class();
                if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), &cls) {
                    let acc = of_list(lean_types::List::from_vec(
                        accepted
                            .iter()
                            .map(|(n, f)| pair_msg(of_name(n), float_msg(*f)))
                            .collect(),
                    ));
                    let past = of_list(lean_types::List::from_vec(past_triggers.foldl(
                        Vec::new(),
                        |mut v, n| {
                            v.push(of_name(n));
                            v
                        },
                    )));
                    let tq = of_list(lean_types::List::from_vec(
                        trigger_queue
                            .iter()
                            .map(|k| pair_msg(float_msg(k.0), of_name(&k.1)))
                            .collect(),
                    ));
                    let qt = of_list(lean_types::List::from_vec(
                        queued
                            .iter()
                            .map(|k| pair_msg(float_msg(k.0), of_name(&k.1)))
                            .collect(),
                    ));
                    let mut msg = MessageData::compose(of_str("acceptedTheorems: "), acc);
                    msg = MessageData::compose(msg, of_str("\npastTriggers: "));
                    msg = MessageData::compose(msg, past);
                    msg = MessageData::compose(msg, of_str("\ntriggerQueue: "));
                    msg = MessageData::compose(msg, tq);
                    msg = MessageData::compose(msg, of_str("\nqueuedTheorems: "));
                    msg = MessageData::compose(msg, qt);
                    crate::core::rt::trace::add_trace(m.inner_mut(), &cls, msg)?;
                }
                let map = sine_qua_non_trigger_map(m.core_mut())?;
                let theorems = theorems_of(&map, &t);
                trigger_queue.remove(&Key(tf, t));
                for (p, pf) in theorems {
                    queued.insert(Key(pf * tf, p));
                }
                continue;
            }
        }
        let Some(Key(qf, q)) = queued.first().cloned() else {
            return Ok(accepted);
        };
        let env = m.env();
        let Some(ci) = crate::env::environment::find_q(env, q.clone(), false)
            .get()
            .cloned()
        else {
            // `getConstInfo q`.
            return crate::meta::imports::throw_unknown_constant::<Obj>(m, q).map(|_| Vec::new());
        };
        for n in super::basic::relevant_constants(m, crate::data::vocab::declaration::ci_type(&ci))?
            .iter()
        {
            if past_triggers.contains(quick, n) || deny_list.contains(quick, n) {
                continue;
            }
            past_triggers = past_triggers.insert(quick, n.clone());
            let f = frequency_score(m, n, frequency_weight)?;
            trigger_queue.insert(Key(qf * depth_factor * f, n.clone()));
        }
        accepted.push((q.clone(), qf));
        queued.remove(&Key(qf, q));
    }
}

/// `Lean.LibrarySuggestions.sineQuaNonSelector depthFactor g config`: Sine Qua Non from the goal's
/// relevant constants.
#[lean_obj::lean_export("Lean.LibrarySuggestions.sineQuaNonSelector", boxed)]
pub fn sine_qua_non_selector(
    m: &mut MetaM<'_>,
    depth_factor: f64,
    g: lean_types::lean::expr::MVarId,
    config: Config,
) -> R<LArray<Suggestion>> {
    let constants = super::basic::mvar_id_get_relevant_constants(m, g)?;
    let r = sine_qua_non(m, constants, config.max_suggestions(), depth_factor, 0.01)?;
    let max = config
        .max_suggestions()
        .to_u64()
        .map_or(usize::MAX, |v| v as usize);
    let mut v: Vec<Suggestion> = r.iter().cloned().collect();
    v.truncate(max);
    Ok(LArray::from_vec(v))
}

/// `Lean.LibrarySuggestions.SineQuaNon.instOrdProdFloatName_lean` (the module's local
/// `Ord (Float × Name)`): by the float, then `Name.cmp`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.instOrdProdFloatName_lean",
    module = "Lean.LibrarySuggestions.SineQuaNon"
)]
pub fn inst_ord_prod_float_name() -> Obj {
    crate::server::support::closure_fn(2, |a| {
        let key = |o: &Obj| {
            let p = lean_types::Prod::<lean_types::Boxed<f64>, Name>::cast_ref(o);
            Key(p.fst().get(), p.snd().clone())
        };
        // `Ordering`: `lt`, `eq`, `gt`.
        Obj::boxed(match key(&a[0]).cmp(&key(&a[1])) {
            Ordering::Less => 0,
            Ordering::Equal => 1,
            Ordering::Greater => 2,
        })
    })
    .into_obj()
}
