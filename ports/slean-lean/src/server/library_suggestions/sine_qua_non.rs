//! Port of `Lean.LibrarySuggestions.SineQuaNon` (`src/Lean/LibrarySuggestions/SineQuaNon.lean`): the
//! "Sine Qua Non" premise selection algorithm (Hodor and Voronkov), Lean v4.34.1: each theorem is
//! triggered by its approximately least frequent symbols. Each module's `.olean` records the
//! triggers of its own theorems (`sineQuaNonExt`, filled at export); the imported maps are combined
//! on first use and cached in `sineQuaNonTriggersRef`.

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

/// `triggerSymbols`' tail: the constants whose (nonzero) frequency is within `maxTolerance` of the
/// least frequent one's, with their frequency relative to it.
fn within_tolerance(frequencies: Vec<(Name, f64)>, max_tolerance: f64) -> Vec<(Name, f64)> {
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

/// `Lean.LibrarySuggestions.SineQuaNon.triggerSymbols ci maxTolerance`: the relevant constants of
/// `ci`'s type (not on the deny list) that are approximately least frequent among them, in the
/// library and the current module, with their frequency relative to the least frequent one.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.triggerSymbols",
    boxed
)]
pub fn trigger_symbols(
    m: &mut MetaM<'_>,
    ci: &ConstantInfo,
    max_tolerance: f64,
) -> R<LArray<lean_types::Prod<Name, lean_types::Boxed<f64>>>> {
    Ok(pairs_array(trigger_symbols_of(m, ci, max_tolerance)?))
}

fn trigger_symbols_of(
    m: &mut MetaM<'_>,
    ci: &ConstantInfo,
    max_tolerance: f64,
) -> R<Vec<(Name, f64)>> {
    use crate::meta::basic::MetaOps as _;
    let deny_list = trigger_deny_list(&m.env());
    let consts = super::basic::relevant_constants(m, crate::data::vocab::declaration::ci_type(ci))?;
    let mut frequencies = Vec::new();
    for n in consts.iter() {
        if deny_list.contains(quick, n) {
            continue;
        }
        // `(← symbolFrequency n) + (← localSymbolFrequency n)`.
        let f = super::symbol_frequency::symbol_frequency(m.core_mut(), n)?
            .add(&super::symbol_frequency::local_symbol_frequency(m, n)?);
        if !f.is_zero() {
            frequencies.push((n.clone(), nat_to_float(&f)));
        }
    }
    Ok(within_tolerance(frequencies, max_tolerance))
}

type TriggerMap = Obj; // `NameMap (List (Name × Float))`
type Triggered = lean_types::List<lean_types::Prod<Name, lean_types::Boxed<f64>>>;

/// `l.orderedInsert (fun x y => x.2 ≤ y.2) (decl, tolerance)`: before the first entry whose
/// tolerance is at least `tolerance`.
fn insert_by_tolerance(l: &Triggered, decl: Name, tolerance: f64) -> Triggered {
    let mut out: Vec<lean_types::Prod<Name, lean_types::Boxed<f64>>> = Vec::new();
    let mut entry = Some(lean_types::Prod::new(
        decl,
        lean_types::Boxed::<f64>::new(tolerance),
    ));
    for p in l.iter() {
        if entry.is_some() && tolerance <= p.snd().get() {
            out.extend(entry.take());
        }
        out.push(p.clone());
    }
    out.extend(entry);
    lean_types::List::from_vec(out)
}

/// `List.orderedInsert r a l` (private to this module): `a` before the first `b` of `l` with
/// `r a b`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.List.orderedInsert",
    erased = [0],
    red_arg(x1, x2, x3)
)]
pub fn ordered_insert(r: Obj, a: Obj, l: lean_types::List<Obj>) -> lean_types::List<Obj> {
    let r = lean_obj::closure::Closure::from_obj(r);
    let mut out: Vec<Obj> = Vec::new();
    let mut a = Some(a);
    for b in l.iter() {
        if let Some(x) = &a
            && r.apply2(x.clone(), b.clone()).unbox() == Some(1)
        {
            out.extend(a.take());
        }
        out.push(b.clone());
    }
    out.extend(a);
    lean_types::List::from_vec(out)
}

/// `List.orderedInsert._auto_3`: the tactic of the auto-param `r`, `by exact (· ≤ ·)`, as
/// `declareTacticSyntax` stores it (no source information, atoms by `mkAtom`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.List.orderedInsert._auto_3",
    module = "Lean.LibrarySuggestions.SineQuaNon"
)]
pub fn ordered_insert_auto_3() -> lean_types::init::prelude::Syntax {
    use crate::compiler::lcnf::basic::{auto_kind, auto_tactic_seq};
    use lean_types::init::prelude::{SourceInfo, Syntax};
    let atom = |s: &str| Syntax::atom(SourceInfo::none(), lean_obj::LString::new(s));
    let node = |kind: &[&str], args: Vec<Syntax>| {
        Syntax::node(SourceInfo::none(), auto_kind(kind), LArray::from_vec(args))
    };
    // `hygieneInfo` with an anonymous identifier.
    let hygiene = node(
        &["hygieneInfo"],
        vec![Syntax::ident(
            SourceInfo::none(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(
                lean_obj::LString::new("[anonymous]"),
            ),
            Name::anonymous(),
            lean_types::List::nil(),
        )],
    );
    let cdot = node(
        &["Lean", "Parser", "Term", "cdot"],
        vec![atom("·"), hygiene.clone()],
    );
    let le = node(&["term_≤_"], vec![cdot.clone(), atom("≤"), cdot]);
    let lparen = node(
        &["Lean", "Parser", "Term", "hygienicLParen"],
        vec![atom("("), hygiene],
    );
    let paren = node(
        &["Lean", "Parser", "Term", "paren"],
        vec![lparen, le, atom(")")],
    );
    auto_tactic_seq(node(
        &["Lean", "Parser", "Tactic", "exact"],
        vec![atom("exact"), paren],
    ))
}

/// `insertTrigger._lam_0`: `fun x y => x.2 ≤ y.2` on `Name × Float` pairs.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.insertTrigger._lam_0",
    boxed
)]
pub fn insert_trigger_lam_0(x: &Obj, y: &Obj) -> bool {
    let tolerance = |o: &Obj| {
        lean_types::Prod::<Name, lean_types::Boxed<f64>>::cast_ref(o)
            .snd()
            .get()
    };
    tolerance(x) <= tolerance(y)
}

/// `Lean.LibrarySuggestions.SineQuaNon.insertTrigger map trigger decl tolerance`: `decl` added to
/// `trigger`'s theorems, by tolerance.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.insertTrigger",
    boxed
)]
pub fn insert_trigger(map: TriggerMap, trigger: Name, decl: Name, tolerance: f64) -> TriggerMap {
    let current = theorems_list(&map, &trigger);
    let updated = insert_by_tolerance(&current, decl, tolerance);
    raw::insert(&quick_obj, map, trigger.into_obj(), updated.into_obj())
}

/// `map.getD trigger []`.
fn theorems_list(map: &TriggerMap, trigger: &Name) -> Triggered {
    match raw::get_entry(&quick_obj, map, trigger.as_obj()) {
        Some((_, v)) => Triggered::from_obj(v.clone()),
        None => lean_types::List::nil(),
    }
}

/// `Lean.LibrarySuggestions.SineQuaNon.prepareTriggers names maxTolerance`: the theorems each
/// symbol triggers among `names` (theorems that are not denied premises), by tolerance.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.prepareTriggers",
    boxed
)]
pub fn prepare_triggers(
    m: &mut MetaM<'_>,
    names: &LArray<Name>,
    max_tolerance: f64,
) -> R<TriggerMap> {
    use crate::meta::basic::MetaOps as _;
    let env = m.env();
    let names: Vec<Name> = names
        .iter()
        .filter(|n| {
            !super::basic::is_denied_premise(env.clone(), (*n).clone(), false)
                && crate::core::original_const_kind::was_originally_theorem(
                    env.clone(),
                    (*n).clone(),
                )
        })
        .cloned()
        .collect();
    let mut map: TriggerMap = raw::empty();
    for name in names {
        // `getConstInfo name`.
        let env = m.env();
        let Some(ci) = crate::env::environment::find_q(env, name.clone(), false)
            .get()
            .cloned()
        else {
            return crate::meta::imports::throw_unknown_constant(m, name);
        };
        for (trigger, tolerance) in trigger_symbols_of(m, &ci, max_tolerance)? {
            map = insert_trigger(map, trigger, name.clone(), tolerance);
        }
    }
    Ok(map)
}

/// `Lean.LibrarySuggestions.SineQuaNon.combineTriggers map₁ map₂`: the sorted union of the
/// triggered theorems of each symbol (`map₂`'s inserted into `map₁`'s).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.combineTriggers"
)]
pub fn combine_triggers(map1: TriggerMap, map2: TriggerMap) -> TriggerMap {
    let entries: Vec<(Obj, Obj)> = raw::foldl(&map2, Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    });
    let mut map = map1.clone();
    for (trigger, decls2) in entries {
        // `map₁.find? trigger`: the first map, not the one being built.
        let combined = match raw::get_entry(&quick_obj, &map1, &trigger) {
            None => decls2,
            Some((_, decls1)) => Triggered::from_obj(decls2)
                .iter()
                .fold(Triggered::from_obj(decls1.clone()), |acc, p| {
                    insert_by_tolerance(&acc, p.fst().clone(), p.snd().get())
                })
                .into_obj(),
        };
        map = raw::insert(&quick_obj, map, trigger, combined);
    }
    map
}

/// `sineQuaNonExt.getState env`: the imported modules' trigger maps, module by module.
fn imported_trigger_maps(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> LArray<LArray<Obj>> {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext = crate::lean_globals::lean::library_suggestions::sine_qua_non::SINE_QUA_NON_EXT.get();
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    let async_mode = ext.to_env_extension().async_mode().clone();
    LArray::from_obj(crate::env::environment::persistent_get_state(
        lean_types::init::prelude::Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj()),
        ext,
        env.clone(),
        &async_mode,
        Name::anonymous(),
    ))
}

/// `Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTriggerMap`: the "sine qua non" triggers of the
/// imported constants, combined from the imported modules' maps on first use and then cached.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTriggerMap",
    boxed,
    red_arg(x1 borrowed, void),
    red_arg_boxed
)]
pub fn sine_qua_non_trigger_map(c: &mut CoreM<'_>) -> R<TriggerMap> {
    use crate::core::rt::core_m::CoreOps as _;
    let r = lean_obj::monad::LeanRef::<Obj>::new(
        crate::lean_globals::lean::library_suggestions::sine_qua_non::SINE_QUA_NON_TRIGGERS_REF
            .get()
            .clone(),
    )
    .expect("an IO.Ref");
    if let Some(map) = lean_types::Option::<Obj>::from_obj(r.get()).get() {
        return Ok(map.clone());
    }
    let mut map: TriggerMap = raw::empty();
    for maps in imported_trigger_maps(&c.env()).iter() {
        for m in maps.iter() {
            map = combine_triggers(map, m.clone());
        }
    }
    r.set(lean_types::Option::some(map.clone()).into_obj());
    Ok(map)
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
#[lean_obj::lean_export(
    "Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTheorems",
    boxed,
    red_arg(x0 borrowed, x2 borrowed, void),
    red_arg_boxed
)]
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
    boxed,
    red_arg(x0 borrowed, x2 borrowed, void),
    red_arg_boxed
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
#[lean_obj::lean_export("_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.frequencyScore", boxed, red_arg(x0 borrowed, x1, x5 borrowed, void), red_arg_boxed)]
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
