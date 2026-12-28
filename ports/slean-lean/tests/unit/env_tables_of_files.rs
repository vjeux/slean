//! The tables of `simp`'s lemmas and of the instances that an import makes from another file's (spec 012 FR5), beside what putting their entries in one
//! after the other makes: by the functions that an import would call (`SimpTheorems.addSimpEntry`, `addInstanceEntry`).

use lean_obj::session::Session;
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value as _};
use lean_types::derive::Inhabited as _;
use lean_types::init::prelude::Name;
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::discr_tree::types::{Key, KeyApi};
use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi, Instances};
use lean_types::lean::meta::tactic::simp::simp_theorems::{
    Origin, OriginApi, OriginView, SimpEntry, SimpEntryApi, SimpEntryView, SimpTheorem,
    SimpTheoremApi, SimpTheorems,
};
use lean_types::lean::scoped_env_extension::{Entry, EntryApi, EntryView};
use lean_types::prelude::*;
use slean_base::random::Random;
use slean_base::sync::Arc;
use slean_tables::{INSTANCES, Kind, SIMP_LEMMAS};
use std::collections::BTreeSet;

type Module = LArray<Entry<Obj>>;

fn name(of: &str, n: usize) -> Name {
    Name::num(
        Name::str(Name::anonymous(), LString::new(of)),
        Nat::small(n),
    )
}

/// A pattern: its first key is one of forty, for half of the patterns one of three, and it has up to three more.
fn pattern(random: &mut Random) -> LArray<Key> {
    let few = random.chance(1, 2);
    let first = random.below(if few { 3 } else { 40 });
    let symbol = |n| Key::r#const(name("s", n), Nat::small(0));
    let more = (0..random.below(4)).map(|_| match random.below(3) {
        0 => Key::star(),
        n => symbol(n),
    });
    LArray::from_vec([symbol(first)].into_iter().chain(more).collect())
}

fn constant(n: usize) -> Expr {
    Expr::r#const(name("c", n), lean_types::List::nil())
}

/// An entry of `simp`'s: mostly a lemma, `n` or `← n`, before or after the subterms, whose number says how often its name was used; else a definition to unfold,
/// or the lemmas that one is unfolded by.
fn simp_entry(random: &mut Random, number: usize) -> SimpEntry {
    let n = random.below(120);
    let priority = Nat::small(number);
    match random.below(8) {
        0 => SimpEntry::to_unfold(name("c", n)),
        1 => SimpEntry::to_unfold_thms(name("c", n), LArray::from_vec(vec![name("by", number)])),
        _ => {
            // (one of twelve goes from right to left)
            let origin = Origin::decl(name("c", n), random.chance(1, 2), random.chance(1, 12));
            let (keys, post) = (pattern(random), random.chance(3, 4));
            let (levels, proof) = (LArray::new(), constant(n));
            let [perm, rfl, backward] = [(); 3].map(|()| random.chance(1, 4));
            SimpEntry::thm(SimpTheorem::mk(
                keys, levels, proof, priority, post, perm, origin, rfl, backward,
            ))
        }
    }
}

fn instance_entry(random: &mut Random, number: usize) -> InstanceEntry {
    let n = random.below(120);
    let named = match random.below(9) {
        0 => lean_types::Option::none(),
        _ => lean_types::Option::some(name("c", n)),
    };
    let order = LArray::from_vec(vec![Nat::small(random.below(3))]);
    let (keys, kind) = (pattern(random), AttributeKind::Global);
    InstanceEntry::mk(keys, constant(n), Nat::small(number), named, order, kind)
}

/// Forty modules with up to nine entries, as an import has them: never freed.
fn modules(random: &mut Random, entry: impl Fn(&mut Random, usize) -> Obj) -> Vec<Module> {
    let mut number = 0;
    let mut of = |random: &mut Random| {
        let entries = (0..random.below(10)).map(|_| {
            number += 1;
            Entry::global(entry(random, number))
        });
        let m = LArray::from_vec(entries.collect());
        m.as_obj().mark_persistent();
        m
    };
    (0..40).map(|_| of(random)).collect()
}

/// `n` files that import some of `all`, most of them nearly what one that still runs does. Each has the very table of `kind` that putting its modules' entries in one
/// after the other makes (`one_by_one`). How many of them `both` holds of, by their entries.
fn files(
    n: usize,
    kind: &'static Kind,
    all: &[Module],
    random: &mut Random,
    one_by_one: impl Fn(&[Obj]) -> Obj,
    both: impl Fn(&[Obj]) -> bool,
) -> usize {
    // (one beside the first of them: whoever is alone makes its table as Lean does, and it's not a file of these)
    let beside = Session::new();
    let of_none = Shared::new(LArray::new());
    let made = beside.run(|| kind.import(0, of_none.get()).is_some());
    assert_eq!(made.ok(), Some(false));
    let mut running: Vec<(Vec<Module>, Arc<Session>)> = Vec::new();
    let mut count = 0;
    for file in 0..n {
        let mut its = all.to_vec();
        random.shuffle(&mut its);
        its.truncate(random.below(all.len()));
        if !running.is_empty() && random.chance(3, 4) {
            its = running[random.below(running.len())].0.clone();
            for _ in 0..random.below(4) {
                let at = random.below(its.len() + 1);
                let m = &all[random.below(all.len())];
                match its.iter().position(|i| i.as_obj().ptr_eq(m.as_obj())) {
                    // (one that it has goes, or stands elsewhere)
                    Some(i) => {
                        let m = its.remove(i);
                        if random.chance(1, 2) {
                            its.insert(random.below(its.len() + 1), m);
                        }
                    }
                    None => its.insert(at, m.clone()),
                }
            }
        }
        let entries: Vec<Obj> = its
            .iter()
            .flat_map(|m| m.iter())
            .map(|e| match e.view() {
                EntryView::Global { a0 } => a0.clone(),
                _ => unreachable!(),
            })
            .collect();
        // each file is a session of its own, which has its table until it ends
        let session = Session::new();
        let list = LArray::from_vec(its.clone());
        let made = session.run(|| kind.import(0, &list).map(|i| i.state));
        let state = made.unwrap().unwrap_or_else(|| panic!("file {file}"));
        let of = |o: &Obj| lean_obj::graph::Walk::new(1 << 24).fingerprint(o).unwrap();
        assert_eq!(of(&state), of(&one_by_one(&entries)), "file {file}");
        count += usize::from(both(&entries));
        if running.len() == 8 {
            running.swap_remove(random.below(8));
        }
        running.push((its, session));
    }
    count
}

/// spec 012 FR5: a file has the table of `simp` lemmas that its own import makes, whatever file it goes on from; among them lemmas of one name in several modules, which
/// take each other's place, those before the subterms and after them, definitions to unfold, and what they're unfolded by. Half of them have a lemma `h` and `← h`, of
/// which the later takes out the earlier, whatever subterms the two are for, with the definition of that name and all that it's unfolded by.
#[test]
fn each_file_has_the_simp_lemmas_that_its_import_makes() {
    let mut random = Random::new(12);
    let all = modules(&mut random, |random, n| simp_entry(random, n).into_obj());
    let one_by_one = |entries: &[Obj]| {
        let add =
            |d, e: &Obj| slean_lean::simp::simp_theorems::add_simp_entry(d, SimpEntry::cast_ref(e));
        let empty = SimpTheorems::default_value();
        entries.iter().fold(empty, add).into_obj()
    };
    let both = |entries: &[Obj]| {
        let mut ways = [BTreeSet::new(), BTreeSet::new()];
        for e in entries {
            if let SimpEntryView::Thm { a0: t } = SimpEntry::cast_ref(e).view()
                && let OriginView::Decl { decl_name, inv, .. } = t.origin().view()
            {
                ways[usize::from(inv)].insert(decl_name.to_string());
            }
        }
        ways[0].intersection(&ways[1]).next().is_some()
    };
    let taken = files(3000, &SIMP_LEMMAS, &all, &mut random, one_by_one, both);
    assert!(taken > 500 && taken < 2500, "{taken}");
}

/// spec 012 FR5: the same of the instances, with and without a name.
#[test]
fn each_file_has_the_instances_that_its_import_makes() {
    let mut random = Random::new(13);
    let all = modules(&mut random, |random, n| {
        instance_entry(random, n).into_obj()
    });
    let one_by_one = |entries: &[Obj]| {
        let add = |d, e: &Obj| {
            slean_lean::meta::instances::add_instance_entry(d, InstanceEntry::cast_ref(e).clone())
        };
        let empty = Instances::default_value();
        entries.iter().fold(empty, add).into_obj()
    };
    files(3000, &INSTANCES, &all, &mut random, one_by_one, |_| false);
}
