//! The stock adapter on module files built here, object by object (slean-olean's compactor).

use slean_base::name;
use slean_base::names::{self, Part as NamePart, hash};
use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::adapter;
use slean_pack::format::Ref;
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use std::path::PathBuf;

#[derive(Default)]
struct Graph(Vec<GNode>);

enum GNode {
    Ctor(u8, Vec<Child<usize>>, Vec<u8>),
    Array(Vec<Child<usize>>),
    Str(String),
    Mpz(bool, Vec<u64>),
    Numbers(u8, Vec<u8>),
}

impl ObjGraph for Graph {
    type Id = usize;
    fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
        Ok(match &self.0[id] {
            GNode::Ctor(tag, fields, scalars) => Node::Ctor {
                tag: *tag,
                fields: fields.clone(),
                scalars,
            },
            GNode::Array(xs) => Node::Array(xs.clone()),
            GNode::Str(s) => Node::String(s.as_bytes(), s.chars().count() as u64),
            GNode::Mpz(below_0, limbs) => Node::Mpz(*below_0, limbs.clone()),
            GNode::Numbers(size, bytes) => Node::ScalarArray(*size, bytes),
        })
    }
}

impl Graph {
    fn add(&mut self, n: GNode) -> Child<usize> {
        self.0.push(n);
        Child::Obj(self.0.len() - 1)
    }

    /// The name whose texts these are, the first one first.
    fn name(&mut self, texts: &[&str]) -> Child<usize> {
        let (mut name, mut its) = (Child::Scalar(1), names::ANONYMOUS_HASH);
        for text in texts {
            its = hash(its, NamePart::Str(text));
            let text = self.add(GNode::Str((*text).into()));
            name = self.add(GNode::Ctor(1, vec![name, text], its.to_le_bytes().into()));
        }
        name
    }

    /// A `ModuleData` (Lean v4.36: imports, constNames, constants, extraConstNames, entries, then
    /// `isModule`) with no constants and one extension whose one entry is `entry`.
    fn module(&mut self, entry: Child<usize>) -> Child<usize> {
        let ext_text = self.add(GNode::Str("ext".into()));
        let ext = self.add(GNode::Ctor(
            1,
            vec![Child::Scalar(1), ext_text],
            7u64.to_le_bytes().into(),
        ));
        self.module_with(ext, vec![entry])
    }

    /// The same with the extension of the name `ext`, which has these entries.
    fn module_with(&mut self, ext: Child<usize>, entries: Vec<Child<usize>>) -> Child<usize> {
        let empty = self.add(GNode::Array(vec![]));
        let entries = self.add(GNode::Array(entries));
        let pair = self.add(GNode::Ctor(0, vec![ext, entries], vec![]));
        let all = self.add(GNode::Array(vec![pair]));
        self.add(GNode::Ctor(
            0,
            vec![empty, empty, empty, empty, all],
            vec![0; 8],
        ))
    }

    fn image(&self, root: Child<usize>) -> Image {
        let bytes = Compactor::new(0x1000_0000)
            .write_part(
                self,
                root,
                slean_base::lean_release::VERSION,
                slean_base::lean_release::GITHASH,
                slean_olean::header::FLAG_GMP,
                2,
            )
            .unwrap();
        Image::from_parts(vec![
            Part::from_vec(PathBuf::from("M.olean"), bytes).unwrap(),
        ])
        .unwrap()
    }
}

/// spec 017 FR50: an object of the entries shaped like an expression that Lean's `Expr.mkData`
/// could not have stored (a bound variable past `2^20 - 1`, as a term of Mathlib.Tactic.Finiteness
/// and Aesop.BuiltinRules.Assumption holds: `mkData` only asserts the range, then shifts it into
/// the data word) is not typed as an expression: it stays generic value rows, and its module's
/// files come back byte for byte.
#[test]
fn an_expression_lean_could_not_make_stays_a_value() {
    let mut g = Graph::default();
    let idx: u64 = 1 << 21;
    let data = (idx + 1).wrapping_shl(44) | 0x1234_5678;
    let bvar = g.add(GNode::Ctor(
        0,
        vec![Child::Scalar(idx << 1 | 1)],
        data.to_le_bytes().into(),
    ));
    let root = g.module(bvar);
    let p = pack_of(&g.image(root));
    assert_eq!(adapter::module_identity(&p).unwrap().0, name!("M").into());
}

/// spec 017 FR51: an array of numbers of 1, 2, 4 or 8 bytes in an entry comes back as it was. A module with any other isn't written, with an error that says which: nobody could read it back,
/// nor an official file with it.
#[test]
fn an_array_of_numbers_that_lean_has_none_of() {
    use slean_pack::form::own::Official;
    use slean_pack::format::Profile;
    for size in 0..=u8::MAX {
        let mut g = Graph::default();
        let numbers = g.add(GNode::Numbers(size, vec![5; 6 * usize::from(size)]));
        let root = g.module(numbers);
        if matches!(size, 1 | 2 | 4 | 8) {
            pack_of(&g.image(root));
            continue;
        }
        let of = |level| {
            (level == 0).then(|| Official {
                level,
                version: 2,
                flags: slean_olean::header::FLAG_GMP,
                base_addr: 0,
                lean_version: String::new(),
                githash: String::new(),
                root,
            })
        };
        let said = adapter::file_of_objects(Profile::Module, &name!("M").into(), &g, of, &[]);
        let (_, said) = said.unwrap_err();
        let why = format!("an array of numbers of {size} bytes");
        assert!(said.to_string().contains(&why), "{said}");
    }
}

/// The pack of the module `M` in `img`, which gives its file back byte for byte.
fn pack_of(img: &Image) -> Pack {
    let pack = adapter::module_pack(&name!("M").into(), img, None, Vec::new()).unwrap();
    let pack = Pack::of_bytes(pack).unwrap();
    let back = adapter::module_files(&pack).unwrap();
    let want = slean_olean::writer::recompact_with(img, true).unwrap();
    assert_eq!(back.len(), 1);
    assert!(back[0].1 == want[0], "the module's file does not come back");
    pack
}

/// spec 017 FR50: a module's functions are found by their names, also one that has none: `Name.anonymous` is no object, and a program can add a function
/// under it.
#[test]
fn a_function_without_a_name() {
    let mut g = Graph::default();
    let ext = g.name(&["Lean", "IR", "declMapExt"]);
    let named = g.name(&["f"]);
    let functions = [Child::Scalar(1), named].map(|name| {
        let nothing = g.add(GNode::Array(vec![]));
        g.add(GNode::Ctor(1, vec![name, nothing], vec![]))
    });
    let root = g.module_with(ext, functions.into());
    let pack = pack_of(&g.image(root));
    let index = slean_pack::index::IrIndex::of(&pack).unwrap();
    let found = [
        names::ANONYMOUS_HASH,
        hash(names::ANONYMOUS_HASH, NamePart::Str("f")),
    ];
    let found = found.map(|hash| index.decls(hash).unwrap().count());
    assert_eq!(found, [1, 1]);
}

/// spec 017 FR50: an array of any number of objects comes back as it was, also one whose strings are so many that the place of one in the list of its piece takes
/// three bytes behind its control byte.
#[test]
fn an_array_of_more_than_a_million_strings() {
    let mut g = Graph::default();
    let strings = (0..(1 << 20) + 5).map(|i| i.to_string());
    let strings: Vec<_> = strings.map(|s| g.add(GNode::Str(s))).collect();
    let array = g.add(GNode::Array(strings));
    let root = g.module(array);
    let pack = pack_of(&g.image(root));
    let values = pack.values().unwrap();
    let last = (0..values.len()).map(|v| values.get(v).unwrap());
    let array = last.max_by_key(|v| v.len()).unwrap();
    let terms = TermTables::of(&pack).unwrap();
    for (i, r) in array.fields().enumerate() {
        let Ref::Str(s) = r.unwrap() else {
            panic!("{i}")
        };
        assert_eq!(terms.str(s).unwrap(), i.to_string());
    }
    assert_eq!(array.len(), (1 << 20) + 5);
}

/// spec 017 FR50: a name among the entries is a name to whoever reads the pack, with a number of any size in it. What Lean
/// makes no name of stays an object: one with a number below 0, with a small number that isn't in its word, or with the
/// hash of another.
#[test]
fn a_name_s_number_has_any_size_in_the_entries() {
    let own = |n: u64| hash(names::ANONYMOUS_HASH, NamePart::Num(n));
    let long = hash(names::ANONYMOUS_HASH, NamePart::Big("18446744073709551621"));
    let limbs = |limbs: &[u64]| GNode::Mpz(false, limbs.to_vec());
    let (last, first) = ((1 << 63) - 1, 1 << 63);
    for (number, stored, name) in [
        (Err(5), own(5), Some("5")),
        (Err(last), own(last), Some("9223372036854775807")),
        (Ok(limbs(&[first])), own(first), Some("9223372036854775808")),
        (
            Ok(limbs(&[u64::MAX])),
            own(u64::MAX),
            Some("18446744073709551615"),
        ),
        (Ok(limbs(&[5, 1])), long, Some("18446744073709551621")),
        (Ok(limbs(&[5, 1])), own(5), None),
        (Ok(limbs(&[first])), long, None),
        (Ok(limbs(&[5])), own(5), None),
        (Ok(GNode::Mpz(true, vec![5, 1])), long, None),
    ] {
        let mut g = Graph::default();
        let number = match number {
            Ok(object) => g.add(object),
            Err(word) => Child::Scalar(word << 1 | 1),
        };
        let fields = vec![Child::Scalar(1), number];
        let entry = g.add(GNode::Ctor(2, fields, stored.to_le_bytes().into()));
        let root = g.module(entry);
        let pack = pack_of(&g.image(root));
        let (values, terms) = (pack.values().unwrap(), TermTables::of(&pack).unwrap());
        let field = |v, i| values.get(v).unwrap().field(i).unwrap();
        // (the entries of the part, its one extension's, and the one of these)
        let Ref::Value(pair) = field(adapter::part_infos(&pack).unwrap()[0].entries, 0) else {
            panic!("an extension's entries");
        };
        let Ref::Value(its) = field(pair, 1) else {
            panic!("its entries");
        };
        let found = match field(its, 0) {
            Ref::Name(n) => Some(terms.kept_name(n).unwrap().to_string()),
            _ => None,
        };
        assert_eq!(found.as_deref(), name, "{stored}");
    }
}

/// The files of the module `M`, as official Lean would write them, one after the other: what each says, and whether it's of the module system.
fn chain(parts: &[(Vec<&str>, usize, bool)]) -> Image {
    let mut its = Vec::new();
    let mut to = Compactor::new(0x1000_0000);
    for (i, (extra, entries, is_module)) in parts.iter().enumerate() {
        let mut g = Graph::default();
        let nothing = g.add(GNode::Array(vec![]));
        let extra: Vec<_> = extra.iter().map(|name| g.name(&[name])).collect();
        let extra = g.add(GNode::Array(extra));
        let ext = g.name(&["ext"]);
        let entries = g.add(GNode::Array(
            (0..*entries)
                .map(|n| Child::Scalar(n as u64 * 2 + 1))
                .collect(),
        ));
        let pair = g.add(GNode::Ctor(0, vec![ext, entries], vec![]));
        let all = g.add(GNode::Array(vec![pair]));
        let mut scalars = vec![0; 8];
        scalars[0] = u8::from(*is_module);
        let root = g.add(GNode::Ctor(
            0,
            vec![nothing, nothing, nothing, extra, all],
            scalars,
        ));
        let (lean, githash) = (
            slean_base::lean_release::VERSION,
            slean_base::lean_release::GITHASH,
        );
        let bytes = to.write_part(
            &Of(i, &g),
            lift(i, root),
            lean,
            githash,
            slean_olean::header::FLAG_GMP,
            2,
        );
        its.push(Part::from_vec(PathBuf::from(format!("M.{i}")), bytes.unwrap()).unwrap());
    }
    Image::from_parts(its).unwrap()
}

/// The objects of a file's own graph, told apart from another file's.
struct Of<'a>(usize, &'a Graph);

fn lift(i: usize, c: Child<usize>) -> Child<(usize, usize)> {
    match c {
        Child::Scalar(word) => Child::Scalar(word),
        Child::Obj(id) => Child::Obj((i, id)),
    }
}

impl ObjGraph for Of<'_> {
    type Id = (usize, usize);
    fn node(&self, (_, id): (usize, usize)) -> slean_olean::Result<Node<'_, (usize, usize)>> {
        let up = |c: &Child<usize>| lift(self.0, *c);
        Ok(match self.1.node(id)? {
            Node::Ctor {
                tag,
                fields,
                scalars,
            } => Node::Ctor {
                tag,
                fields: fields.iter().map(up).collect(),
                scalars,
            },
            Node::Array(xs) => Node::Array(xs.iter().map(up).collect()),
            Node::String(b, n) => Node::String(b, n),
            Node::Mpz(neg, limbs) => Node::Mpz(neg, limbs),
            _ => unreachable!("no other one is made here"),
        })
    }
}

/// spec 017 FR50: what stands in Lake's traces for one of a module's official files is another number where that file is another, whichever thing it says otherwise: its extra names, its
/// entries, or whether it's of the module system; and the same for those before it. (Each file says these for itself, and what the module's row has is the first one's.)
#[test]
fn what_stands_for_a_file_goes_by_all_that_it_says() {
    type Says = (Vec<&'static str>, usize, bool);
    let as_it_was: Vec<Says> = vec![
        (vec!["a"], 1, true),
        (vec!["a", "b"], 1, true),
        (vec!["a", "b", "c"], 1, true),
        (vec![], 0, true),
        (vec!["d"], 2, true),
    ];
    // (in the order in which they're shown: `.olean`, `.ir.sig`, `.ir`, `.olean.server`, `.olean.private`)
    let shown = [0, 3, 4, 1, 2];
    let made = |all: &[Says]| {
        let (data, code) = (chain(&all[..3]), chain(&all[3..]));
        let pack =
            adapter::module_pack(&name!("M").into(), &data, Some(&code), Vec::new()).unwrap();
        let pack = Pack::of_bytes(pack).unwrap();
        let files: Vec<Vec<u8>> = adapter::module_files(&pack)
            .unwrap()
            .into_iter()
            .map(|f| f.1)
            .collect();
        let sums = adapter::part_hashes(&pack).unwrap();
        assert_eq!((files.len(), sums.len()), (5, 5));
        (files, sums)
    };
    let (files, sums) = made(&as_it_was);
    let changes: [fn(&mut Says); 6] = [
        |says| says.0.push("z"),
        |says| _ = says.0.pop(),
        |says| says.0.reverse(),
        |says| says.0.clear(),
        |says| says.1 += 1,
        |says| says.2 = !says.2,
    ];
    let mut asked = 0;
    for part in 0..5 {
        for change in changes {
            let mut all = as_it_was.clone();
            change(&mut all[part]);
            // (`.olean` alone says of the first three whether there are any others)
            if all == as_it_was || part < 3 && all[part].2 != as_it_was[part].2 {
                continue;
            }
            let (now, others) = made(&all);
            let mut is_other = false;
            for (place, at) in shown.into_iter().enumerate() {
                is_other |= files[at] != now[at];
                assert_eq!(
                    is_other,
                    sums[place] != others[place],
                    "{all:?}: the file {at}"
                );
            }
            assert!(is_other);
            asked += 1;
        }
    }
    assert!(asked > 15, "{asked}");
}

/// spec 014 FR90: a module whose code holds a constant isn't made into a pack, which has no place for it. (An import refuses such files, too.)
#[test]
fn a_constant_in_a_module_s_code_is_refused() {
    let mut g = Graph::default();
    let empty = g.add(GNode::Array(vec![]));
    let (name, truth) = (g.name(&["hidden"]), g.name(&["True"]));
    let data = |n: u64| n.to_le_bytes().to_vec();
    let ty = g.add(GNode::Ctor(4, vec![truth, Child::Scalar(1)], data(0)));
    let cval = g.add(GNode::Ctor(0, vec![name, Child::Scalar(1), ty], vec![]));
    let ax = g.add(GNode::Ctor(0, vec![cval], vec![0; 8]));
    let info = g.add(GNode::Ctor(0, vec![ax], vec![]));
    let (names, constants) = (
        g.add(GNode::Array(vec![name])),
        g.add(GNode::Array(vec![info])),
    );
    let code = g.add(GNode::Ctor(
        0,
        vec![empty, names, constants, empty, empty],
        vec![0; 8],
    ));
    let nothing = g.add(GNode::Ctor(0, vec![empty; 5], vec![0; 8]));
    let (code, nothing) = (g.image(code), g.image(nothing));
    let made =
        |code: &Image| adapter::module_pack(&name!("M").into(), &nothing, Some(code), Vec::new());
    assert!(made(&nothing).is_ok());
    let refused = made(&code).unwrap_err().to_string();
    assert!(
        refused.contains("the module's code holds the constant hidden"),
        "{refused}"
    );
    assert!(adapter::code_pack(&name!("M").into(), &code).is_err());
}

/// spec 014 FR90, spec 012 FR45: an import doesn't find the constants of a module by their names where two of them have one: Lean refuses it, unless the two go together. (With `x : True` before
/// `x : False` the import had one of them, and the kernel took a proof of `False` where it was the second.)
#[test]
fn a_module_with_one_name_twice() {
    use slean_base::term_data::{self, Levels};
    use slean_pack::together::{File, Functions, Place};
    let of = |names: &[&str]| {
        let mut g = Graph::default();
        let empty = g.add(GNode::Array(vec![]));
        let truth = g.name(&["True"]);
        let word = term_data::expr_const(
            hash(names::ANONYMOUS_HASH, NamePart::Str("True")),
            Levels::NONE,
        );
        let ty = g.add(GNode::Ctor(
            4,
            vec![truth, Child::Scalar(1)],
            word.to_le_bytes().into(),
        ));
        let names: Vec<_> = names.iter().map(|name| g.name(&[name])).collect();
        let info = |name: &Child<usize>| {
            let cval = g.add(GNode::Ctor(0, vec![*name, Child::Scalar(1), ty], vec![]));
            let ax = g.add(GNode::Ctor(0, vec![cval], vec![0; 8]));
            g.add(GNode::Ctor(0, vec![ax], vec![]))
        };
        let constants = names.iter().map(info).collect();
        let (names, constants) = (g.add(GNode::Array(names)), g.add(GNode::Array(constants)));
        let root = g.add(GNode::Ctor(
            0,
            vec![empty, names, constants, empty, empty],
            vec![0; 8],
        ));
        let its =
            adapter::module_pack(&name!("M").into(), &g.image(root), None, Vec::new()).unwrap();
        let its = slean_pack::merge::package(&[&Pack::of_bytes(its).unwrap()]).unwrap();
        std::sync::Arc::new(Pack::of_bytes(its).unwrap())
    };
    let place = Place {
        module: 0,
        levels: [Some(0), None],
        functions: Functions::Others(0),
    };
    let counts = |names: &[&str]| {
        File::new(&of(names), 0)
            .expect("it has an index")
            .add(0, place)
    };
    assert_eq!(counts(&["x", "y"]), Some([2, 0]));
    assert_eq!(counts(&["x", "x"]), None);
    assert_eq!(counts(&["x", "y", "x"]), None);
}

/// The module `module`, outside the module system, with these axioms, each `True`, and these functions. `listed` says of each function that's an axiom here as well whether the
/// `extraConstNames` name it all the same.
fn with_names(
    module: &str,
    names: &[String],
    functions: &[String],
    listed: impl Fn(&str) -> bool,
) -> Pack {
    use slean_base::term_data::{self, Levels};
    let mut g = Graph::default();
    let empty = g.add(GNode::Array(vec![]));
    let truth = g.name(&["True"]);
    let word = term_data::expr_const(
        hash(names::ANONYMOUS_HASH, NamePart::Str("True")),
        Levels::NONE,
    );
    let ty = g.add(GNode::Ctor(
        4,
        vec![truth, Child::Scalar(1)],
        word.to_le_bytes().into(),
    ));
    // (`extraConstNames`: those that are no constants, and some that are)
    let extra = functions
        .iter()
        .filter(|name| !names.contains(name) || listed(name));
    let extra = extra.map(|name| g.name(&[name])).collect();
    let extra = g.add(GNode::Array(extra));
    let names: Vec<_> = names.iter().map(|name| g.name(&[name])).collect();
    let info = |name: &Child<usize>| {
        let cval = g.add(GNode::Ctor(0, vec![*name, Child::Scalar(1), ty], vec![]));
        let ax = g.add(GNode::Ctor(0, vec![cval], vec![0; 8]));
        g.add(GNode::Ctor(0, vec![ax], vec![]))
    };
    let constants = names.iter().map(info).collect();
    let mut functions = functions.to_vec();
    functions.sort_by_key(|n| slean_base::names::Name::from_iter([NamePart::Str(n)]).lean_hash());
    let functions = functions.iter().map(|name| {
        let name = g.name(&[name]);
        g.add(GNode::Ctor(1, vec![name, Child::Scalar(1)], vec![]))
    });
    let functions = functions.collect();
    let functions = g.add(GNode::Array(functions));
    let ext = g.name(&["Lean", "IR", "declMapExt"]);
    let pair = g.add(GNode::Ctor(0, vec![ext, functions], vec![]));
    let entries = g.add(GNode::Array(vec![pair]));
    let (names, constants) = (g.add(GNode::Array(names)), g.add(GNode::Array(constants)));
    let root = g.add(GNode::Ctor(
        0,
        vec![empty, names, constants, extra, entries],
        vec![0; 8],
    ));
    let module = [NamePart::Str(module)].into_iter().collect();
    Pack::of_bytes(adapter::module_pack(&module, &g.image(root), None, Vec::new()).unwrap())
        .unwrap()
}

/// spec 012 FR45: which modules of an import have a name is what each of its files says, wherever its modules are: each in a file of its own, some of them in packages' files, or in two copies of one.
/// And each name that two of its modules have is told, with where it is, whichever imports the process had before, and which modules those had in which files. (A module that's built again is in another
/// file, and has other names.) Asked of 200 imports made up of 40 modules, by several threads, beside what goes through all of them.
#[test]
fn who_has_a_name_wherever_the_modules_are() {
    use slean_pack::merge;
    use slean_pack::together::{At, File, Functions, Place, Scope, Together};
    use std::collections::BTreeMap;
    use std::sync::Arc;
    const MODULES: u32 = 40;
    // Of each module two versions: names that it alone has, some that others have, too (one of these no other module of its package's file: what's 300 and more), and some that are a constant and a
    // function.
    let its = |module: u32, version: u32| {
        let name = |n: u32| format!("x{n}");
        let (own, far) = (1_000 + 100 * module, module % 30);
        let constants =
            (0..20)
                .map(|i| own + 7 * version + i)
                .chain([module / 2, 100 + module % 9, 300 + far]);
        let constants = constants
            .chain((module < 30).then_some(350 + far))
            .map(name);
        let functions = (0..6).map(|i| own + 5 * version + 4 * i).chain([
            module / 2,
            200 + module % 5,
            400 + far,
        ]);
        let functions = functions
            .chain((module >= 30).then_some(350 + far))
            .map(name);
        (constants.collect::<Vec<_>>(), functions.collect::<Vec<_>>())
    };
    // (whether the `extraConstNames` of a module name a function that's a constant of it, too: of every third module some)
    let listed = |module: u32, name: &str| module % 3 == 0 && !name.ends_with('3');
    let made = |i: usize| {
        let (module, version) = (i as u32 / 2, i as u32 % 2);
        let (constants, functions) = its(module, version);
        let name = format!("M{module}");
        Arc::new(with_names(&name, &constants, &functions, |name| {
            listed(module, name)
        }))
    };
    let own = slean_base::desks::each(2 * MODULES as usize, made);
    // The packages: three of ten modules of the first version each, and the first one once more, with the same bytes.
    let package = |k: usize| {
        let all: Vec<&Pack> = (10 * k..10 * k + 10).map(|m| &*own[2 * m]).collect();
        merge::package(&all).unwrap()
    };
    let packages: Vec<Arc<Pack>> = [0, 1, 2, 0]
        .iter()
        .map(|k| Arc::new(Pack::of_bytes(package(*k)).unwrap()))
        .collect();
    let hash_of = |n: &str| slean_base::names::Name::from_iter([NamePart::Str(n)]).lean_hash();
    let all_names: Vec<String> = (0..500)
        .chain(1_000..1_000 + 100 * MODULES)
        .map(|n| format!("x{n}"))
        .collect();
    let ask = |import: usize| {
        let mut state = (import as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mut below = |n: u32| {
            state = (state ^ state >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ state >> 7;
            (state >> 33) as u32 % n
        };
        // Which modules, in which order, and where each is: in one of its own files, or in a package's.
        let mut modules: Vec<u32> = (0..MODULES).filter(|_| below(3) != 0).collect();
        let first = below(MODULES) as usize % modules.len();
        modules.rotate_left(first);
        let how = below(4);
        let mut files: Vec<File> = Vec::new();
        let mut of = BTreeMap::<(bool, u32), usize>::new();
        let mut want: BTreeMap<String, Vec<(u32, bool)>> = BTreeMap::new();
        for (number, &module) in (0..).zip(&modules) {
            let in_a_package = module < 30 && (how == 0 || how < 3 && below(3) != 0);
            let version = if in_a_package { 0 } else { below(2) };
            let (key, pack, row) = match in_a_package {
                true => {
                    let copy = if module < 10 && below(2) == 0 {
                        3
                    } else {
                        module / 10
                    };
                    ((true, copy), &packages[copy as usize], module % 10)
                }
                false => ((false, module), &own[(2 * module + version) as usize], 0),
            };
            let at = *of.entry(key).or_insert_with(|| {
                files.push(File::new(pack, module).expect("it has an index"));
                files.len() - 1
            });
            // (what the module's official file says, by the file's part)
            let parts = slean_pack::adapter::part_infos(pack).unwrap();
            let part = parts.iter().find(|part| part.module == row).expect("one");
            let place = Place {
                module: number,
                levels: [Some(0), (number % 2 == 0).then_some(0)],
                functions: Functions::Others(part.extra),
            };
            let (constants, functions) = its(module, version);
            assert_eq!(
                files[at].add(row, place).map(|n| n[0]),
                Some(constants.len() as u32)
            );
            // (`extraConstNames` leave out most of what's a constant of the module)
            let functions = functions
                .into_iter()
                .filter(|n| !constants.contains(n) || listed(module, n))
                .map(|n| (n, true));
            for (name, is_function) in constants
                .iter()
                .cloned()
                .map(|n| (n, false))
                .chain(functions)
            {
                want.entry(name).or_default().push((number, is_function));
            }
        }
        let all = Together::of(files).expect("files that can be read");
        let tables = |at: &At| slean_pack::terms::TermTables::of(&all.files[at.file as usize].pack);
        let is = |at: &At, name: &str| {
            tables(at)?.is_name(all.name(at)?, &[NamePart::Str(name)].into_iter().collect())
        };
        for name in &all_names {
            let its = want.get(name).map_or(&[][..], |its| its);
            for is_function in [false, true] {
                let found = all
                    .any(Scope::Private, is_function, hash_of(name), |at| {
                        is(at, name)
                    })
                    .unwrap();
                let there = its.iter().any(|(_, function)| *function == is_function);
                // (a function that's a constant of the same module is found, whether or not `extraConstNames` name it)
                match found {
                    Some(at) => assert!(
                        its.iter().any(|(module, _)| *module == at.module),
                        "{import} {name}"
                    ),
                    None => assert!(!there, "{import} {name}"),
                }
            }
        }
        let several = all.of_several().unwrap().into_iter().map(|several| {
            let its = |scope: usize| {
                several.its[scope]
                    .iter()
                    .map(|at| (at.module, at.is_function))
            };
            // (which functions there are the private scope says)
            let [all, shown]: [Vec<_>; 2] =
                [its(0).collect(), its(1).filter(|its| !its.1).collect()];
            (several.name.to_string(), [all, shown])
        });
        // (a name that one module has is said, too, where two names begin alike)
        let of_two =
            |its: &[(u32, bool)]| its.first().map(|its| its.0) != its.last().map(|its| its.0);
        let several = several.filter(|(_, its)| of_two(&its[0]));
        let several: BTreeMap<String, [Vec<(u32, bool)>; 2]> = several.collect();
        let public = |its: &[(u32, bool)]| {
            its.iter()
                .copied()
                .filter(|(module, is_function)| !is_function && module % 2 == 0)
                .collect()
        };
        let two = want.iter().filter(|(_, its)| of_two(its));
        let two = two.map(|(name, its)| (name.clone(), [its.clone(), public(its)]));
        let two: BTreeMap<String, [Vec<(u32, bool)>; 2]> = two.collect();
        let other = two
            .iter()
            .find(|(name, its)| several.get(*name) != Some(its));
        assert_eq!(
            other,
            None,
            "{import}: {:?}",
            other.map(|(name, _)| several.get(name))
        );
        assert_eq!(several.len(), two.len());
        // What the import comes to first under each of these names, what's to be settled with that, and what isn't found, in its order: as one module after the other says.
        let in_two = all.in_two().unwrap();
        let mut first = BTreeMap::new();
        for its in &in_two.names {
            let constants = its.constants.map(|its| its.map(|at| at.module));
            let of = (its.first.module, its.first.is_function);
            first.insert(its.name.to_string(), (of, constants));
        }
        let wants = two.iter().map(|(name, its)| {
            let first = |its: &[(u32, bool)]| its.iter().find(|its| !its.1).map(|its| its.0);
            (name.clone(), (its[0][0], [first(&its[0]), first(&its[1])]))
        });
        assert!(first.into_iter().eq(wants), "{import}");
        for (scope, later) in in_two.later.iter().enumerate() {
            assert!(later.is_sorted());
            let of = |(at, i): &(At, usize)| (in_two.names[*i].name.to_string(), at.module);
            let mut later: Vec<_> = later.iter().map(of).collect();
            later.sort();
            let wants = two.iter().flat_map(|(name, its)| {
                let its = its[scope].iter().filter(|its| !its.1).skip(1);
                its.map(|its| (name.clone(), its.0))
            });
            assert!(later.into_iter().eq(wants), "{import}");
        }
        assert!(in_two.taken.is_sorted_by_key(|(at, ..)| *at));
        let of = |(at, by, name): &(At, u32, _)| {
            let name: &slean_base::names::Name = name;
            (name.to_string(), (at.module, at.is_function), *by)
        };
        let mut taken: Vec<_> = in_two.taken.iter().map(of).collect();
        taken.sort();
        let wants = two.iter().flat_map(|(name, its)| {
            let by = its[0][0];
            let others = its[0].iter().filter(move |its| its.0 != by.0);
            let others = others.filter(move |its| its.1 || by.1);
            others.map(move |its| (name.clone(), *its, by.0))
        });
        assert!(taken.into_iter().eq(wants), "{import}");
        several.len()
    };
    let several = slean_base::desks::each(200, ask);
    assert!(several.iter().sum::<usize>() > 1_000);
}

/// spec 015 FR92, spec 017 FR59: a file says of a module whether its functions are in the order in which Lean looks for one by halves. (Lean doesn't find a function of a module whose functions a
/// program has put into another order, and the index would have.)
#[test]
fn a_module_with_functions_in_another_order() {
    let is_in_order = |names: &[&str]| {
        let mut g = Graph::default();
        let empty = g.add(GNode::Array(vec![]));
        let functions = names.iter().map(|name| {
            let name = g.name(&[name]);
            g.add(GNode::Ctor(1, vec![name, Child::Scalar(1)], vec![]))
        });
        let functions = functions.collect();
        let functions = g.add(GNode::Array(functions));
        let ext = g.name(&["Lean", "IR", "declMapExt"]);
        let pair = g.add(GNode::Ctor(0, vec![ext, functions], vec![]));
        let entries = g.add(GNode::Array(vec![pair]));
        let root = g.add(GNode::Ctor(
            0,
            vec![empty, empty, empty, empty, entries],
            vec![0; 8],
        ));
        let its =
            adapter::module_pack(&name!("M").into(), &g.image(root), None, Vec::new()).unwrap();
        slean_pack::index::is_in_order(&Pack::of_bytes(its).unwrap(), 0)
    };
    let mut names = ["f", "g", "h", "i", "j"];
    names.sort_by_key(|n| {
        slean_base::names::Name::from_iter([slean_base::names::Part::Str(n)]).lean_hash()
    });
    assert_eq!(is_in_order(&names), Some(true));
    let mut others = names;
    others.swap(1, 2);
    assert_eq!(is_in_order(&others), Some(false));
    assert_eq!(
        is_in_order(&[&names[..], &names[4..]].concat()),
        Some(false),
        "one twice"
    );
    assert_eq!(is_in_order(&[]), Some(true));
}

/// spec 003 FR18: a module's data is what whoever builds its objects takes it for, or the file is refused: its imports are `Import`s, and its entries pairs of a name and an array. (An import with
/// another object there ended the process, and `leanchecker` said that the file was right.) Of a pack whose rows say something else: the module as Lean has it doesn't become one.
#[test]
fn a_module_whose_data_is_no_module_s() {
    use slean_pack::format::value_kind;
    use slean_pack::raw::Error;
    let mut g = Graph::default();
    let empty = g.add(GNode::Array(vec![]));
    let (module, ext) = (g.name(&["Other"]), g.name(&["ext"]));
    let import = g.add(GNode::Ctor(0, vec![module], vec![1, 0, 0, 0, 0, 0, 0, 0]));
    let entries = g.add(GNode::Array(vec![Child::Scalar(3)]));
    let pair = g.add(GNode::Ctor(0, vec![ext, entries], vec![]));
    let (imports, lists) = (
        g.add(GNode::Array(vec![import])),
        g.add(GNode::Array(vec![pair])),
    );
    let root = g.add(GNode::Ctor(
        0,
        vec![imports, empty, empty, empty, lists],
        vec![0; 8],
    ));
    let right = pack_of(&g.image(root));
    let part = adapter::part_infos(&right).unwrap().remove(0);
    adapter::is_module_data(&right, &part).unwrap();
    // The value rows: of the lists, of what's in them, and of the pair's array.
    let values = right.values().unwrap();
    let first = |row: u32, i: usize| match values.get(row).unwrap().field(i).unwrap() {
        Ref::Value(v) => v,
        other => panic!("{other:?}"),
    };
    let (import, pair) = (first(part.imports, 0), first(part.entries, 0));
    let array = first(pair, 1);
    let Ref::Name(name) = values.get(pair).unwrap().field(0).unwrap() else {
        panic!("no name")
    };
    // What a library's file says with the kind and the number of a value changed, or a reference.
    let says = |row: Option<(u32, u8, u8)>, reference: Option<(u32, usize, Ref)>| {
        let changed =
            slean_pack::form::changed::with_values(&right, |r, (kind, tag, refs, scalars)| {
                if let Some((_, k, t)) = row.filter(|row| row.0 == r) {
                    (*kind, *tag) = (k, t);
                    // (an array has none)
                    scalars.retain(|_| k == value_kind::CTOR);
                }
                if let Some((_, i, to)) = reference.filter(|its| its.0 == r) {
                    refs[i] = to;
                }
            });
        let pack = Pack::of_bytes(changed.unwrap()).unwrap();
        adapter::is_module_data(&pack, &adapter::part_infos(&pack).unwrap()[0])
    };
    says(None, None).unwrap();
    let ctor = value_kind::CTOR;
    let changes = [
        (
            "an import with another number",
            Some((import, ctor, 1)),
            None,
        ),
        (
            "an import that is an array",
            Some((import, value_kind::ARRAY, 0)),
            None,
        ),
        (
            "an import of no name",
            None,
            Some((import, 0, Ref::Scalar(7))),
        ),
        (
            "a name for an import",
            None,
            Some((part.imports, 0, Ref::Name(name))),
        ),
        (
            "imports that are no array",
            Some((part.imports, ctor, 0)),
            None,
        ),
        ("a pair with another number", Some((pair, ctor, 3)), None),
        ("entries that are no array", Some((array, ctor, 0)), None),
        (
            "entries that are a name",
            None,
            Some((pair, 1, Ref::Name(name))),
        ),
        (
            "entries of no name",
            None,
            Some((pair, 0, Ref::Value(array))),
        ),
        (
            "a name for a pair",
            None,
            Some((part.entries, 0, Ref::Name(name))),
        ),
        (
            "lists that are no array",
            Some((part.entries, ctor, 0)),
            None,
        ),
    ];
    for (what, row, reference) in changes {
        let said = says(row, reference).unwrap_err();
        let is_said = matches!(
            said,
            adapter::Error::Pack(Error::Shape { .. } | Error::Directory(_))
        );
        assert!(is_said, "{what}: {said}");
    }
    // (an importer makes the pair of its two halves, and would leave out what's behind them)
    let changed = slean_pack::form::changed::with_values(&right, |r, (_, _, _, scalars)| {
        if r == pair {
            scalars.extend([0; 8]);
        }
    });
    let pack = Pack::of_bytes(changed.unwrap()).unwrap();
    let said = adapter::is_module_data(&pack, &adapter::part_infos(&pack).unwrap()[0]).unwrap_err();
    assert!(
        matches!(said, adapter::Error::Pack(Error::Shape { .. })),
        "a pair with a word behind it: {said}"
    );
}

/// spec 017 FR51: a module with a cell or a promise in an entry isn't written, and whoever says so doesn't look into it first: a cell can hold itself, and so can a task, and a file with such
/// an object is an error. (Dec 29, 2026: that went on until the memory was full.)
#[test]
fn an_object_that_holds_itself_is_refused() {
    use slean_pack::form::own::Official;
    use slean_pack::format::Profile;
    /// A `ModuleData` whose one entry is an object that holds itself; it says no more than so many times what an object is.
    struct Endless {
        entry: fn(Child<usize>) -> Node<'static, usize>,
        left: std::cell::Cell<u32>,
    }
    impl ObjGraph for Endless {
        type Id = usize;
        fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
            let left = self.left.get().checked_sub(1);
            self.left
                .set(left.expect("the same objects again and again"));
            const HASH: [u8; 8] = [1; 8];
            Ok(match id {
                0 => Node::Ctor {
                    tag: 0,
                    fields: [1, 1, 1, 1, 2].map(Child::Obj).into(),
                    scalars: &[0; 8],
                },
                1 => Node::Array(vec![]),
                2 => Node::Array(vec![Child::Obj(3)]),
                // (a pair whose name is none)
                3 => Node::Ctor {
                    tag: 0,
                    fields: vec![Child::Obj(4), Child::Obj(5)],
                    scalars: &[],
                },
                4 => Node::Ctor {
                    tag: 1,
                    fields: vec![Child::Scalar(1), Child::Scalar(1)],
                    scalars: &HASH,
                },
                5 => Node::Array(vec![Child::Obj(6)]),
                _ => (self.entry)(Child::Obj(6)),
            })
        }
    }
    let entries: [(fn(_) -> _, &str); 5] = [
        // (nor does it end where a task got itself from a cell: Lean allows that)
        (Node::Task, "an object that holds itself"),
        (Node::Thunk, "an object that holds itself"),
        (Node::Ref, "a mutable reference (`IO.Ref`)"),
        (Node::Promise, "a promise (`IO.Promise`)"),
        (
            |c| Node::Closure {
                fun: 0,
                arity: 2,
                fixed: vec![c],
            },
            "a closure",
        ),
    ];
    for (entry, what) in entries {
        let graph = Endless {
            entry,
            left: 1000.into(),
        };
        let of = |level| {
            (level == 0).then(|| Official {
                level,
                version: 2,
                flags: 0,
                base_addr: 0,
                lean_version: String::new(),
                githash: String::new(),
                root: Child::Obj(0),
            })
        };
        let said = adapter::file_of_objects(Profile::Module, &name!("M").into(), &graph, of, &[]);
        let (_, said) = said.unwrap_err();
        assert!(said.to_string().contains(what), "{said}");
        // (nor as an official file, which has cells)
        let graph = Endless {
            entry,
            left: 1000.into(),
        };
        let mut to = slean_olean::writer::Compactor::new(0);
        to.allow_closures = true;
        let said = to.compact(&graph, Child::Obj(0)).unwrap_err();
        assert!(
            said.to_string().contains("an object that holds itself"),
            "{said}"
        );
    }
}
