//! spec 043 FR20: what the structures are known by whose fields' reads are told (`env::raw_fields`).

use lean_obj::closure::Closure;
use lean_obj::{Kind, LArray, LString, LTask, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::lean::environment::kinds;
use slean_lean::env::raw_fields::{For, Shape, a_files_text, before_read, tells_of_moves, watched};
use slean_rt::lean::{ANY_MAY_BE_A_FILES, Boxed, Held};
use std::sync::atomic::Ordering;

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
    use lean_types::lean::elab::command::kinds::{Context, State};
    use lean_types::lean::elab::info_tree::types::kinds::InfoState;
    use lean_types::lean::language::basic::kinds::SnapshotTask;
    use lean_types::lean::message::kinds::BaseMessage;
    use lean_types::lean::parser::types::kinds as parser;
    use lean_types::lean::widget::types::kinds::WidgetInstance;
    let kernel = a::<kinds::KernelEnvironment>(&[a::<SMap<Obj, Obj>>(&[])]);
    let two = made(0, &[kernel.clone(), kernel.clone()], 0);
    let constant = made(0, &[name(), task(), task()], 1);
    let of_the_file = LString::new("a file's text");
    a_files_text(&of_the_file);
    let of_the_file = of_the_file.into_obj();
    let map = a::<FileMap>(&[of_the_file.clone(), array(&[number(0)])]);
    let piece = a::<SubstringRaw>(&[of_the_file.clone(), number(1), number(2)]);
    let place = made(0, &[number(3), number(4)], 0);
    let some = |x| made(1, &[x], 0);
    let node = made(1, &[number(0), name(), array(&[])], 0);
    let stack = made(0, &[array(&[]), number(0)], 0);
    let gives = Closure::from_fn(1, |_| Obj::boxed(0)).into_obj();
    let context = made(0, &[number(0), number(0), number(0), array(&[])], 1);
    let empty = || made(0, &[array(&[])], 0);
    // (`PersistentArray`)
    let trees = made(0, &[empty(), array(&[]), number(0), number(0)], 8);
    vec![
        a::<kinds::LeanEnvironment>(&[two]),
        kernel,
        a::<kinds::AsyncConst>(&[constant, number(0), task()]),
        a::<kinds::ModuleData>(&[number(0), number(0), number(0), number(0), array(&[])]),
        a::<parser::InputContext>(&[of_the_file, text(), map.clone(), number(6)]),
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
        a::<InfoState>(&[empty(), empty(), trees]),
        {
            let mut of_a_command = vec![number(0); 12];
            of_a_command.push(array(&[task()]));
            a::<State>(&of_a_command)
        },
        // (with a tree of names, the quotation contexts, and with what its linters hand on)
        a::<State>(&{
            let contexts = made(0, &[number(1), name(), number(0), number(1), number(1)], 0);
            let mut its = vec![number(0); 12];
            (its[3], its[11]) = (contexts, some(task()));
            its
        }),
        // (`Name.num`)
        made(2, &[name(), number(9)], 8),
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
        Some(tag) => {
            let is_marked = || LString::cast_ref(held).is_marked_as_a_files();
            let any = || ANY_MAY_BE_A_FILES.load(Ordering::Relaxed) != 0;
            (h.first..=h.last).contains(&tag) && (!h.a_files || is_marked() || any())
        }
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
    !reads_of(number, Some(o), value).reads.is_empty()
}

/// What a command whose fresh names begin with the number 1 notes there.
fn reads_of(number: u32, o: Option<&Obj>, value: &Obj) -> slean_record::Recording {
    let read = || {
        slean_record::numbers_from(1);
        before_read(number, o, value);
    };
    slean_record::recording(read).1
}

/// spec 043 FR20: the interpreter and compiled code tell of a read only where the object holds what its structure is known by. So each object whose read is noted
/// must hold that: each structure, and all that one gets by putting something else into one field of it. An object that is noted and not told of would be a read
/// that a command made and nobody knows of: an old answer after an edit. (In a process of its own: where entries of a module wait to be built, as other tests leave
/// them, a read of the extensions' states asks for the list of all extensions, and nobody has initialized that here.)
#[test]
fn what_a_structure_is_known_by_is_what_is_asked_of_it() {
    use lean_types::lean::elab::command::kinds::State;
    use lean_types::lean::elab::info_tree::types::kinds::InfoState;
    if !crate::goes_on_alone("env_raw_fields::what_a_structure_is_known_by_is_what_is_asked_of_it")
    {
        return;
    }
    // (who has a fresh name's number noted: `slean_base::numbers`)
    slean_lean::reuse::batch::install_read_hooks();
    // (a file's text is one as soon as its commands are recorded)
    let ((structures, others), _) = slean_record::recording(|| (structures(), others()));
    let all: Vec<_> = [For::All, For::Recording]
        .into_iter()
        .flat_map(watched)
        .collect();
    assert_eq!(all.len(), 46);
    // Where something is made, and nothing noted: all that every process is told of but `extensions` and `exts?`.
    let noted = |of: (u8, usize), field| {
        let its = |(_, i, s, _): &&(u32, u32, Shape, _)| {
            (s.objects, s.scalars, *i) == (of.0, of.1, field)
        };
        all.iter().find(its).expect("it's told of").0
    };
    // (a persistent array says by itself that it's one. In a structure whose other fields aren't as an `InfoState`'s it's somebody else's, and nobody has to be told.)
    let trees = noted(InfoState::STRUCTURE, 2);
    // (what the linters above have noted: nobody knows by what it's otherwise, so whoever reads it isn't given back)
    let entries = noted(State::STRUCTURE, 12);
    // (the contexts that the commands above have taken: nobody knows by what they're others, so whoever reads them isn't given back)
    let contexts = noted(State::STRUCTURE, 3);
    let noted = [
        noted(kinds::KernelEnvironment::STRUCTURE, 3),
        noted(kinds::AsyncConst::STRUCTURE, 1),
    ];
    let silent: Vec<u32> = watched(For::All)
        .map(|(n, ..)| n)
        .filter(|n| !noted.contains(n))
        .collect();
    for (n, field, shape, known_by) in &all {
        let of_shape = || structures.iter().filter(|o| is_of(o, shape));
        if silent.contains(n) {
            // (known as the others of its structure are, whose question is the same; a module's are asked by the array itself, and a map that's made later by what
            // slean keeps behind its fields)
            let same = |(m, _, s, k): &&(u32, u32, Shape, &[Held])| {
                let shapes = [s, shape].map(|s| (s.constructor, s.objects, s.scalars));
                !silent.contains(m) && shapes[0] == shapes[1] && k == known_by
            };
            let by_itself = known_by.len() == 1 && u32::from(known_by[0].field) == *field;
            let is_map = shape.constructor == lean_obj::later::NUMBER;
            assert!(
                all.iter().any(|w| same(&w)) || by_itself || is_map,
                "field {n}"
            );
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
                    let is_known = known || *n == trees && i != *field as usize;
                    assert!(is_known || !noted, "field {n}, with {x:?} in {i}");
                }
            }
        }
        // where nobody may look at the object it's any of them that can hold such a value: the command isn't given back, or is told of by the value
        let held = |o: &Obj| {
            o.ctor()
                .expect("a structure")
                .field(*field as usize)
                .clone()
        };
        let one = of_shape().find(|o| known_by.iter().all(|h| holds(o, h)));
        let value = one.map_or(number(0), held);
        let noted = reads_of(*n, None, &value);
        // (but for what only an import has: that's never freed, so it never loses a part)
        let is_map = shape.constructor == lean_obj::later::NUMBER;
        let modules = (kinds::KernelEnvironment::STRUCTURE, 2);
        if is_map || ((shape.objects, shape.scalars), *field) == modules {
            assert!(noted.reads.is_empty(), "field {n}");
            continue;
        }
        let by_the_object = tells_of_moves(*n) && *n != trees;
        let is_volatile = by_the_object || *n == entries || *n == contexts;
        assert_eq!(noted.is_volatile(), is_volatile, "field {n}");
        assert!(!noted.reads.is_empty(), "field {n}");
    }
}

/// spec 043 FR35, FR20: a piece of a text that isn't a file's, of a name that a program cuts up, says nothing of where something stands in one: code asks that in place, by the mark that the
/// file's own text has, and nobody is called. A copy has none, and nothing else goes by it. A persistent text can't have one: then who's called asks.
#[test]
fn a_piece_of_another_text_is_no_place() {
    if !crate::goes_on_alone("env_raw_fields::a_piece_of_another_text_is_no_place") {
        return;
    }
    use lean_types::init::prelude::kinds::SubstringRaw;
    let [a_file_s, another, persistent] = [(); 3].map(|()| LString::new("a.b"));
    persistent.as_obj().mark_persistent();
    // (which of its fields' reads are noted, and of which of them anybody is told)
    let told = |text: &LString| {
        let piece = a::<SubstringRaw>(&[text.as_obj().clone(), number(1), number(2)]);
        let of_it = watched(For::Recording).filter(|(_, _, shape, _)| is_of(&piece, shape));
        let of_it: Vec<_> = of_it.collect();
        let noted = of_it.iter().filter(|w| is_noted((w.0, w.1), &piece));
        let told = of_it
            .iter()
            .filter(|w| w.3.iter().all(|h| holds(&piece, h)));
        [noted.count(), told.count()]
    };
    slean_record::recording(|| a_files_text(&a_file_s));
    assert_eq!([&a_file_s, &another].map(told), [[3, 3], [0, 0]]);
    let copy = a_file_s.clone().append("");
    assert!(!copy.is_marked_as_a_files() && a_file_s.is_marked_as_a_files());
    slean_record::recording(|| a_files_text(&persistent));
    assert_eq!(
        [&a_file_s, &another, &persistent].map(told),
        [[3, 3], [0, 3], [3, 3]]
    );
}

/// spec 043 FR34: a run is told by the value that's read, whatever object has it, also one that may have lost some of its parts: a module's data by an array
/// that an import never frees, the map of an environment's constants by itself, the modules of all names by a name that it has, the modules' files by one of
/// them, and the count of heartbeats by a number that slean took for it. So a program's own structure of any of these shapes says nothing. (In a process of
/// its own: what its runs ask is written down in all of it.)
#[test]
fn what_a_run_reads_of_the_imports_is_known_by_its_value() {
    use lean_types::lean::compacted_region::CompactedRegion;
    use lean_types::lean::core_m::kinds::Cold;
    use lean_types::lean::data::s_map::kinds::SMap;
    use slean_rt::containers::{HashMapExt as _, asked};
    let alone = slean_base::env::SLEAN_INTERNAL_TEST_ALONE;
    if !alone.is_set() {
        let test = "env_raw_fields::what_a_run_reads_of_the_imports_is_known_by_its_value";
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
    /// How many heartbeats the run's contexts say.
    const COUNT: u64 = 4_567;
    let kept = array(&[number(1)]);
    kept.mark_persistent();
    // (a map from names, or one of a program's from numbers)
    let names = |empty: bool| -> Obj {
        type Map = lean_types::lean_std::data::hash_map::basic::HashMap<Name, Nat>;
        let map = Map::empty();
        match empty {
            true => map.into_obj(),
            false => map
                .insert(Name::cast_ref(&name()).clone(), Nat::small(5))
                .into_obj(),
        }
    };
    let numbers = || -> Obj {
        type Map = lean_types::lean_std::data::hash_map::basic::HashMap<Nat, Nat>;
        Map::empty().insert(Nat::small(3), Nat::small(5)).into_obj()
    };
    let region = CompactedRegion::from_obj(a::<
        lean_types::lean::compacted_region::kinds::CompactedRegion,
    >(&[text()]));
    // by the shape: which fields are watched, and what in them is the imports'; then other things that the same field of a user's structure can have
    let shape = |(objects, scalars): (u8, usize)| (0, objects, scalars);
    let of = |s: (u8, u8, usize), field: u32| (s, field);
    let data = shape(kinds::ModuleData::STRUCTURE);
    let kernel = shape(kinds::KernelEnvironment::STRUCTURE);
    let mut told = vec![
        (of(kernel, 2), names(false)),
        (
            of(shape(kinds::EnvironmentHeader::STRUCTURE), 2),
            array(&[region.into_obj()]),
        ),
        (
            of(shape(Cold::STRUCTURE), 6),
            Nat::from_u64(COUNT).into_obj(),
        ),
    ];
    told.extend((1..=4).map(|field| (of(data, field), kept.clone())));
    let nothing = |field: u32, of: (u8, u8, usize)| -> Vec<Obj> {
        let mut all = others();
        all.extend([names(true), numbers()]);
        all.push(array(&[a::<SMap<Obj, Obj>>(&[names(true), number(0)])]));
        all.push(Nat::from_u64(COUNT + 1).into_obj());
        if (of, field) != (shape(Cold::STRUCTURE), 6) {
            all.push(Nat::from_u64(COUNT).into_obj());
        }
        all
    };
    let whole = |(number, value): (u32, &Obj)| {
        let run = lean_obj::session::Session::new();
        let its = run.run(|| {
            let run = asked::Run::begins();
            asked::count_taken(COUNT);
            before_read(number, None, value);
            run.takes()
        });
        its.unwrap().whole
    };
    for (n, field, s, _) in watched(For::Asked) {
        let of = (s.constructor, s.objects, s.scalars);
        let its = told.iter().filter(|(at, _)| *at == (of, field));
        for (_, value) in its {
            assert!(
                !whole((n, value)).is_empty(),
                "{of:?}, field {field}: {value:?}"
            );
        }
        for value in nothing(field, of) {
            let said = whole((n, &value));
            assert!(
                said.is_empty(),
                "{of:?}, field {field}: {value:?}: {said:?}"
            );
        }
    }
    // the map of constants: a program that reads it out of an environment looks names up there itself
    let constants = |imported: &Obj| a::<SMap<Obj, Obj>>(&[imported.clone(), number(0)]);
    let its = |(_, field, s, _): &(u32, u32, Shape, _)| (s.objects, *field) == (kernel.1, 0);
    let (n, ..) = watched(For::Asked).find(its).expect("`constants`");
    let [imported, another, own] = [names(false), names(false), numbers()];
    // (what others see of the imports can be nothing at all)
    let empty = names(true);
    let run = lean_obj::session::Session::new();
    let its = run.run(|| {
        before_read(n, None, &constants(&imported));
        before_read(n, None, &constants(&own));
        before_read(n, None, &constants(&empty));
        [&imported, &another, &own, &empty].map(asked::is_given)
    });
    assert_eq!(its.unwrap(), [true, false, false, true]);
}
