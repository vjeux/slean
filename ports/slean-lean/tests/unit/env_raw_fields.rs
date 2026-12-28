//! spec 043 FR20: what the structures are known by whose fields' reads are told (`env::raw_fields`).

use lean_obj::closure::Closure;
use lean_obj::{Kind, LArray, LString, LTask, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::lean::environment::kinds;
use slean_lean::env::raw_fields::{For, Shape, before_read, watched};
use slean_rt::lean::{Boxed, Held};

fn number(n: usize) -> Obj {
    Obj::boxed(n)
}

fn made(tag: u8, fields: &[Obj], scalars: usize) -> Obj {
    Obj::new_ctor_from(tag, fields.to_vec(), &vec![0; scalars])
}

fn text() -> Obj {
    LString::new("a text").into_obj()
}

fn array(of: &[Obj]) -> Obj {
    LArray::from_slice(of).into_obj()
}

fn task() -> Obj {
    LTask::pure(number(0)).into_obj()
}

fn name() -> Obj {
    Name::str(Name::anonymous(), LString::new("a")).into_obj()
}

/// A structure `K` that begins with `fields`, with `box(0)` in the others.
fn a<K: Kind>(fields: &[Obj]) -> Obj {
    let (objects, scalars) = K::STRUCTURE;
    let rest = std::iter::repeat_with(|| number(0));
    let all = fields.iter().cloned().chain(rest).take(objects.into());
    made(0, &all.collect::<Vec<_>>(), scalars)
}

/// An object of each structure whose fields are watched.
fn structures() -> Vec<Obj> {
    use lean_types::init::prelude::kinds::SubstringRaw;
    use lean_types::lean::data::declaration_range::kinds::DeclarationRange;
    use lean_types::lean::data::position::kinds::FileMap;
    use lean_types::lean::data::s_map::kinds::SMap;
    use lean_types::lean::elab::command::kinds::Context;
    use lean_types::lean::language::basic::kinds::SnapshotTask;
    use lean_types::lean::message::kinds::BaseMessage;
    use lean_types::lean::parser::types::kinds as parser;
    use lean_types::lean::widget::types::kinds::WidgetInstance;
    let kernel = a::<kinds::KernelEnvironment>(&[a::<SMap<Obj, Obj>>(&[])]);
    let two = made(0, &[kernel.clone(), kernel.clone()], 0);
    let constant = made(0, &[name(), task(), task()], 1);
    let map = a::<FileMap>(&[text(), array(&[number(0)])]);
    let piece = a::<SubstringRaw>(&[text(), number(1), number(2)]);
    let place = made(0, &[number(3), number(4)], 0);
    let some = |x| made(1, &[x], 0);
    let node = made(1, &[number(0), name(), array(&[])], 0);
    let stack = made(0, &[array(&[]), number(0)], 0);
    let gives = Closure::from_fn(1, |_| Obj::boxed(0)).into_obj();
    let context = made(0, &[number(0), number(0), number(0), array(&[])], 1);
    vec![
        a::<kinds::LeanEnvironment>(&[two]),
        kernel,
        a::<kinds::AsyncConst>(&[constant, number(0), task()]),
        a::<kinds::ModuleData>(&[number(0), number(0), number(0), number(0), array(&[])]),
        a::<parser::InputContext>(&[text(), text(), map.clone(), number(6)]),
        a::<Context>(&[text(), map.clone(), number(0), number(5)]),
        map,
        // (`SourceInfo.original`)
        made(0, &[piece.clone(), number(1), piece.clone(), number(2)], 0),
        piece,
        a::<parser::ParserState>(&[
            stack,
            number(0),
            number(7),
            number(0),
            number(0),
            array(&[number(0)]),
        ]),
        a::<BaseMessage<Obj>>(&[text(), place.clone(), number(0), text(), number(0)]),
        a::<DeclarationRange>(&[place.clone(), number(1), place, number(2)]),
        a::<WidgetInstance>(&[name(), gives]),
        a::<parser::CacheableParserContext>(&[number(0), number(0), some(number(8)), array(&[])]),
        a::<parser::TokenCacheEntry>(&[number(1), number(2), node.clone()]),
        a::<parser::ParserCacheKey>(&[context, name(), number(3)]),
        a::<parser::ParserCacheEntry>(&[node, number(0), number(9), number(0)]),
        a::<SnapshotTask<Obj>>(&[number(0), some(number(0)), number(0), task()]),
    ]
}

/// What a field may hold: a number in a word or an object of its own, a text, an array, a name, a task, a function, two numbers, a text and an array, and one
/// thing.
fn others() -> Vec<Obj> {
    let two = |a, b| made(0, &[a, b], 0);
    vec![
        number(0),
        number(7),
        Nat::from_limbs(&[1, 1]).into_obj(),
        text(),
        array(&[]),
        array(&[number(0)]),
        name(),
        task(),
        Closure::from_fn(1, |_| Obj::boxed(0)).into_obj(),
        two(number(7), number(8)),
        two(text(), array(&[number(0)])),
        made(1, &[number(7)], 0),
    ]
}

fn is_of(o: &Obj, s: &Shape) -> bool {
    o.is_exactly(s.constructor, s.objects, s.scalars)
}

/// Whether `o` holds `h`, as the interpreter and compiled code ask.
fn holds(o: &Obj, h: &Held) -> bool {
    let held = o.ctor().expect("a structure").field(h.field.into());
    match held.tag() {
        Some(tag) => (h.first..=h.last).contains(&tag),
        None => match h.boxed {
            Boxed::None => false,
            Boxed::Zero => held.unbox() == Some(0),
            Boxed::Any => true,
        },
    }
}

/// Whether anything is noted when `field` of `o` is read, which is watched as `number`.
fn is_noted((number, field): (u32, u32), o: &Obj) -> bool {
    let value = o.ctor().expect("a structure").field(field as usize);
    let ((), noted) = slean_record::recording(|| before_read(number, Some(o), value));
    !noted.reads.is_empty()
}

/// spec 043 FR20: the interpreter and compiled code tell of a read only where the object holds what its structure is known by. So each object whose read is noted
/// must hold that: each structure, and all that one gets by putting something else into one field of it. An object that is noted and not told of would be a read
/// that a command made and nobody knows of: an old answer after an edit. (In a process of its own: where entries of a module wait to be built, as other tests leave
/// them, a read of the extensions' states asks for the list of all extensions, and nobody has initialized that here.)
#[test]
fn what_a_structure_is_known_by_is_what_is_asked_of_it() {
    if !crate::goes_on_alone("env_raw_fields::what_a_structure_is_known_by_is_what_is_asked_of_it")
    {
        return;
    }
    let (structures, others) = (structures(), others());
    let all: Vec<_> = [For::All, For::Recording]
        .into_iter()
        .flat_map(watched)
        .collect();
    assert_eq!(all.len(), 42);
    // `irBaseExts`, `serverBaseExts` and `entries`: something is built, and nothing noted
    let silent = [1, 2, 4];
    for (n, field, shape, known_by) in &all {
        let of_shape = || structures.iter().filter(|o| is_of(o, shape));
        if silent.contains(n) {
            // (known as the others of its structure are, whose question is the same; a module's are asked by the array itself)
            let same = |(m, _, s, k): &&(u32, u32, Shape, &[Held])| {
                let shapes = [s, shape].map(|s| (s.constructor, s.objects, s.scalars));
                !silent.contains(m) && shapes[0] == shapes[1] && k == known_by
            };
            let is_entries = known_by.len() == 1 && u32::from(known_by[0].field) == *field;
            assert!(all.iter().any(|w| same(&w)) || is_entries, "field {n}");
        } else if !known_by.is_empty() {
            let any = of_shape().any(|o| is_noted((*n, *field), o));
            assert!(any, "field {n}: no example");
        }
        for o in of_shape() {
            let fields = o.ctor().expect("a structure").fields();
            for (i, x) in (0..fields.len()).flat_map(|i| others.iter().map(move |x| (i, x))) {
                let mut changed = fields.to_vec();
                changed[i] = x.clone();
                let changed = made(shape.constructor, &changed, shape.scalars);
                for o in [o, &changed] {
                    let known = known_by.iter().all(|h| holds(o, h));
                    let noted = is_noted((*n, *field), o);
                    assert!(known || !noted, "field {n}, with {x:?} in {i}");
                }
            }
        }
        // where nobody may look at the object it's any of them: the command isn't given back
        let ((), noted) = slean_record::recording(|| before_read(*n, None, &number(0)));
        assert!(noted.is_volatile(), "field {n}");
    }
}

/// spec 043 FR34: a run is told of a module's data by the array that's read, which an import never frees: also of an object that may have lost some of its
/// parts, and not of a program's own structure of that shape, whose arrays can go. (In a process of its own: what its runs ask is written down in all of
/// it.)
#[test]
fn an_import_s_data_is_known_by_its_arrays() {
    use slean_rt::containers::asked;
    let alone = slean_base::env::SLEAN_INTERNAL_TEST_ALONE;
    if !alone.is_set() {
        let test = "env_raw_fields::an_import_s_data_is_known_by_its_arrays";
        let ran = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env(alone.name, "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&ran.stdout);
        assert!(ran.status.success() && said.contains("1 passed"), "{ran:?}");
        return;
    }
    asked::begin();
    let data = |arrays: &[Obj; 5]| made(0, arrays, 1);
    let own: [Obj; 5] = std::array::from_fn(|n| array(&[number(n)]));
    let kept: [Obj; 5] = std::array::from_fn(|n| {
        let array = array(&[number(n)]);
        array.mark_persistent();
        array
    });
    let shape = |s: &Shape| (s.constructor, s.objects, s.scalars) == (0, 5, 1);
    let these: Vec<_> = watched(For::Asked)
        .filter(|(_, _, s, _)| shape(s))
        .collect();
    assert_eq!(these.iter().map(|w| w.1).collect::<Vec<_>>(), [1, 2, 3, 4]);
    for (n, field, ..) in these {
        for (arrays, is_told) in [(&own, false), (&kept, true)] {
            let (o, value) = (data(arrays), &arrays[field as usize]);
            for o in [Some(&o), None] {
                let run = lean_obj::session::Session::new();
                let its = run.run(|| {
                    before_read(n, o, value);
                    asked::take()
                });
                let whole = its.unwrap().whole;
                assert_eq!(!whole.is_empty(), is_told, "field {field}: {whole:?}");
            }
        }
    }
}
