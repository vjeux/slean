//! Random C++ libraries in parts (spec 035 FR51): a program with what it uses of one within it says what the program says that the host's linker makes of the same object files in an archive, and
//! has what each file does before `main` that its code asks for by name. (By the session that read the parts. Whoever changes the rule, `parts/first.rs`, takes some thousand for [`MANY`] once.)

use super::{Dir, bare, library, run, taken};
use object::read::{Object as _, ObjectSection as _, ObjectSymbol as _};
use slean_base::random::Random;
use slean_base::sync::Mutex;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// How many are asked, the first ones. (With the first rule there was, a file's initializers were missing in every sixth.)
const MANY: u64 = 48;
/// And these, in which some were with the second one, which asked no function's own copy what it catches.
const ONCE_WRONG: [u64; 9] = [387, 395, 423, 425, 602, 1532, 1632, 2329, 2779];

/// Which files have a function.
#[derive(Clone, Copy, PartialEq)]
enum Whose {
    /// C++'s inline function, which each file that calls it has.
    Inline,
    /// A template's, which each file has as [`Has`] says.
    Template,
    /// A header's `static` one: each file has its own.
    Header,
    /// That file's.
    Files(usize),
}

/// How a file has a template's function or type.
#[derive(Clone, Copy, PartialEq)]
enum Has {
    /// It's made there where it's used.
    Made,
    /// It's declared as another file's (`extern template`), and how it's made isn't said there;
    Declared,
    /// or it is, and a compiler may take it into a caller.
    Shown,
    /// It's made there for the others.
    ForAll,
}

struct Function {
    whose: Whose,
    calls: Vec<usize>,
    /// The variables that it reads, each of which something before `main` makes, by their sort and number: a header's `static` one, an inline one, a template's, or one of a file's.
    reads: Vec<(usize, usize)>,
    /// The type of what it catches.
    catches: Option<usize>,
    adds: usize,
}

impl Function {
    fn name(&self, i: usize) -> String {
        match self.whose {
            Whose::Inline => format!("u{i}"),
            Whose::Template => format!("t{i}<1>"),
            Whose::Header => format!("h{i}"),
            Whose::Files(_) => format!("f{i}"),
        }
    }
}

/// How many variables there are of each sort, and how many types are thrown.
const VARIABLES: usize = 2;
const THROWN: usize = 2;

/// What every file begins with.
const HEAD: &str =
    "extern \"C\" { extern int done; extern volatile int zero; void may_throw(int); }
struct Made { int is; Made(int v) { is = v + zero; } };
template <int N> struct Kept { static Made is; };
template <int N> Made Kept<N>::is(3000 + 7 * N);
";

/// The texts of a library's files, and its functions. What a file does first is to say so in `done`, by a bit of its own.
fn texts(by: &mut Random) -> (Vec<String>, Vec<Function>) {
    let (files, n) = (2 + by.below(5), 4 + by.below(9));
    let functions = (0..n).map(|i| {
        let whose = match by.below(10) {
            0..3 if i > 0 => Whose::Inline,
            3..6 if i > 0 => Whose::Template,
            6 if i > 0 => Whose::Header,
            _ => Whose::Files(by.below(files)),
        };
        let calls = (i + 1..n).filter(|j| by.chance(if *j < i + 4 { 45 } else { 15 }, 100));
        let calls = calls.collect();
        let all = (0..4).flat_map(|sort| (0..VARIABLES).map(move |v| (sort, v)));
        Function {
            whose,
            calls,
            reads: all.filter(|_| by.chance(12, 100)).collect(),
            catches: by.chance(20, 100).then(|| by.below(THROWN)),
            adds: 1 + by.below(97),
        }
    });
    let functions: Vec<Function> = functions.collect();
    // (the templates' functions by their numbers, and the types behind them)
    let mut has = vec![vec![Has::Made; n + THROWN]; files];
    for t in 0..n + THROWN {
        for file in &mut has {
            use Has::*;
            file[t] = *by.pick(&[Made, Made, Declared, Declared, Shown, ForAll]);
        }
        if !has.iter().any(|file| file[t] == Has::ForAll) {
            has[by.below(files)][t] = Has::ForAll;
        }
    }
    let texts = has.iter().enumerate();
    let texts = texts.map(|(file, has)| text(by, file, files, has, &functions));
    (texts.collect(), functions)
}

fn text(by: &mut Random, file: usize, files: usize, has: &[Has], functions: &[Function]) -> String {
    let mut s = String::from(HEAD);
    for v in 0..VARIABLES {
        let is_read = functions.iter().any(|f| f.reads.contains(&(0, v)));
        if by.chance(70, 100) || is_read {
            s += &format!("static Made s{v}({});\n", 1000 + 7 * v);
        }
        s += &format!("inline Made i{v}({});\n", 2000 + 7 * v);
        s += &match file == v % files {
            true => format!("Made o{v}({});\n", 4000 + 7 * v),
            false => format!("extern Made o{v};\n"),
        };
    }
    let declared = |has: Has| matches!(has, Has::Declared | Has::Shown);
    for (t, has) in has[functions.len()..].iter().enumerate() {
        s +=
            &format!("template <int N> struct T{t} {{ int is; T{t}(int n); virtual ~T{t}(); }};\n");
        if declared(*has) {
            s += &format!("extern template struct T{t}<1>;\n");
        }
        if *has != Has::Declared {
            s += &format!(
                "template <int N> T{t}<N>::T{t}(int n) : is(n) {{}}\ntemplate <int N> T{t}<N>::~T{t}() {{}}\n"
            );
        }
        if *has == Has::ForAll {
            s += &format!("template struct T{t}<1>;\n");
        }
    }
    for (i, f) in functions.iter().enumerate() {
        s += &match f.whose {
            Whose::Inline => format!("inline int u{i}(int n);\n"),
            Whose::Header => format!("static int h{i}(int n);\n"),
            Whose::Files(_) => format!("extern \"C\" int f{i}(int n);\n"),
            Whose::Template if declared(has[i]) => {
                format!("template <int N> int t{i}(int n);\nextern template int t{i}<1>(int);\n")
            }
            Whose::Template => format!("template <int N> int t{i}(int n);\n"),
        };
    }
    let (may_stay, mut order) = (by.chance(60, 100), (0..functions.len()).collect::<Vec<_>>());
    by.shuffle(&mut order);
    for i in order {
        let f = &functions[i];
        let stays = match may_stay && by.chance(50, 100) {
            true => "__attribute__((noinline)) ",
            false => "",
        };
        s += &match f.whose {
            Whose::Inline => format!("{stays}inline int u{i}"),
            Whose::Header => format!("{stays}static int h{i}"),
            Whose::Files(its) if its == file => format!("extern \"C\" {stays}int f{i}"),
            Whose::Template if has[i] != Has::Declared => {
                format!("template <int N> {stays}int t{i}")
            }
            _ => continue,
        };
        s += &format!("(int n) {{ n = n * 3 + {}; ", f.adds);
        for (sort, v) in &f.reads {
            let its = [
                format!("s{v}"),
                format!("i{v}"),
                format!("Kept<{v}>::is"),
                format!("o{v}"),
            ];
            s += &format!("n += {}.is; ", its[*sort]);
        }
        if let Some(t) = f.catches {
            s += &format!(
                "try {{ may_throw(n); }} catch (const T{t}<1> &) {{ n -= 1; }} catch (int thrown) {{ n ^= thrown; }} "
            );
        }
        for c in &f.calls {
            s += &format!("n = n % 100003 + {}(n); ", functions[*c].name(*c));
        }
        s += "return n; }\n";
    }
    for (i, f) in functions.iter().enumerate() {
        if f.whose == Whose::Template && has[i] == Has::ForAll {
            s += &format!("template int t{i}<1>(int);\n");
        }
    }
    if by.chance(70, 100) {
        s += &format!(
            "static struct First{file} {{ First{file}() {{ done |= {}; }} }} first;\n",
            1 << file
        );
    }
    s
}

/// Something in a file that a linker takes or leaves by itself, by its section and where it begins there. On Linux that's a section: each function and each variable has one. On macOS it's what begins at a
/// name.
type Thing = (usize, u64);

/// An object file, and where its things begin.
struct Parsed<'a> {
    file: object::File<'a>,
    begins: BTreeSet<Thing>,
    /// What belongs to a function though that doesn't refer to it: its table for what's thrown there.
    beside: BTreeMap<Thing, Vec<Thing>>,
}

impl<'a> Parsed<'a> {
    fn of(data: &'a [u8]) -> Parsed<'a> {
        let file = object::File::parse(data).unwrap();
        let sections = file.sections().map(|s| (s.index().0, s.address()));
        let mut begins: BTreeSet<Thing> = sections.collect();
        if cfg!(target_os = "macos") {
            let named = file.symbols();
            begins.extend(named.filter_map(|s| Some((s.section_index()?.0, s.address()))));
        }
        let mut made = Parsed {
            file,
            begins,
            beside: BTreeMap::new(),
        };
        made.beside = match cfg!(target_os = "macos") {
            true => made.by_lines(),
            false => made.by_names(),
        };
        made
    }

    /// Of the sections' names: a function's table has the function's.
    fn by_names(&self) -> BTreeMap<Thing, Vec<Thing>> {
        let sections = self.file.sections();
        let sections: BTreeMap<&str, usize> =
            sections.map(|s| (s.name().unwrap(), s.index().0)).collect();
        let table = |(name, at): (&&str, &usize)| {
            let of = name.strip_prefix(".text.")?;
            let table = sections.get(&*format!(".gcc_except_table.{of}"))?;
            Some(((*at, 0), vec![(*table, 0)]))
        };
        sections.iter().filter_map(table).collect()
    }

    /// Of the unwinder's lines, each of 32 bytes: the function at its begin, and its table 24 bytes behind that.
    fn by_lines(&self) -> BTreeMap<Thing, Vec<Thing>> {
        let mut all = BTreeMap::new();
        for s in self.file.sections() {
            if s.name().unwrap() != "__compact_unwind" {
                continue;
            }
            let data = s.data().unwrap();
            let mut leads = BTreeMap::new();
            for (at, relocation) in s.relocations() {
                let there = data[at as usize..][..8].try_into().unwrap();
                let there = u64::from_le_bytes(there);
                let to = match relocation.target() {
                    object::RelocationTarget::Symbol(s) => {
                        let s = self.file.symbol_by_index(s).unwrap();
                        s.section_index()
                            .map(|of| self.thing(of.0, s.address() + there))
                    }
                    object::RelocationTarget::Section(of) => Some(self.thing(of.0, there)),
                    _ => None,
                };
                leads.extend(to.map(|to| (at, to)));
            }
            for (at, function) in leads.iter().filter(|(at, _)| **at % 32 == 0) {
                let table = leads.get(&(at + 24)).copied();
                all.insert(*function, table.into_iter().collect());
            }
        }
        all
    }

    /// What's at the address `at` of the section `of`.
    fn thing(&self, of: usize, at: u64) -> Thing {
        *self.begins.range(..=(of, at)).next_back().unwrap()
    }

    /// The symbols that `thing` refers to. (What goes by a place alone is a text or a number.)
    fn asks(&self, thing: Thing) -> Vec<object::Symbol<'a, '_>> {
        let of = object::SectionIndex(thing.0);
        let section = self.file.section_by_index(of).unwrap();
        let its = section.relocations().filter(|(at, _)| {
            // (on macOS counted from the section's begin, and a thing's address isn't)
            self.thing(thing.0, section.address() + at) == thing
        });
        let named = its.filter_map(|(_, relocation)| match relocation.target() {
            object::RelocationTarget::Symbol(s) => Some(self.file.symbol_by_index(s).unwrap()),
            _ => None,
        });
        named.collect()
    }

    /// What it does before `main`.
    fn first(&self) -> Vec<Thing> {
        let is = |name: &str| name.starts_with(".init_array") || name == "__mod_init_func";
        let sections = self.file.sections().filter(|s| is(s.name().unwrap()));
        let sections: BTreeSet<usize> = sections.map(|s| s.index().0).collect();
        let its = self.begins.iter().filter(|(of, _)| sections.contains(of));
        its.copied().collect()
    }
}

/// The files that the code which `wanted` reach asks for, each by its first name's: what's in a file itself is that one's, and so is what a function of its own asks for where another file's stands for
/// it. By the object files alone.
fn asked_for(files: &[PathBuf], wanted: &[&str]) -> BTreeSet<usize> {
    let data: Vec<Vec<u8>> = files.iter().map(|f| std::fs::read(f).unwrap()).collect();
    let objects: Vec<Parsed<'_>> = data.iter().map(|d| Parsed::of(d)).collect();
    let mut defined = BTreeMap::new();
    for (f, o) in objects.iter().enumerate() {
        for s in o.file.symbols().filter(|s| s.is_global()) {
            if let Some(of) = s.section_index() {
                let its = (f, o.thing(of.0, s.address()));
                defined.entry(bare(s.name().unwrap())).or_insert(its);
            }
        }
    }
    let (mut all, mut seen) = (BTreeSet::new(), BTreeSet::new());
    let mut next: Vec<(usize, Thing, bool)> = Vec::new();
    for name in wanted {
        let (f, its) = defined[*name];
        next.push((f, its, true));
    }
    while let Some((f, thing, by_name)) = next.pop() {
        let of = &objects[f];
        if by_name && all.insert(f) {
            next.extend(of.first().into_iter().map(|its| (f, its, false)));
        }
        if !seen.insert((f, thing)) {
            continue;
        }
        let beside = of.beside.get(&thing).into_iter().flatten();
        next.extend(beside.map(|table| (f, *table, false)));
        for s in of.asks(thing) {
            next.extend(match s.section_index() {
                Some(own) => Some((f, of.thing(own.0, s.address()), false)),
                None => defined
                    .get(bare(s.name().unwrap()))
                    .map(|(f, its)| (*f, *its, true)),
            });
        }
    }
    all
}

/// What's wrong with the `case`-th library.
fn one(case: u64) -> Vec<String> {
    let mut by = Random::of_case(1, case);
    let dir = Dir::new(&format!("any-{case}"));
    let (texts, functions) = texts(&mut by);
    let nothing = "extern \"C\" { void nothing(void) {} void set_up_a_program(void) {} int done; volatile int zero; void may_throw(int n) { throw n; } }\n";
    let mut objects = vec![dir.object("nothing.cpp", nothing)];
    for (i, text) in texts.iter().enumerate() {
        let level = by.pick(&["-O0", "-O1", "-O2"]);
        objects.push(dir.object_at(level, &format!("a{i}.cpp"), text));
    }
    let files = functions.iter().enumerate();
    let files = files.filter(|(_, f)| matches!(f.whose, Whose::Files(_)));
    let names: Vec<String> = files.map(|(i, f)| f.name(i)).collect();
    let all: Vec<&str> = names.iter().map(|name| &**name).collect();
    let library = library(&dir, &objects, &[&*all, &["done"]].concat()).unwrap();
    let archive = dir.file("all.a");
    run(Command::new("ar").arg("rcs").arg(&archive).args(&objects));

    let mut wrong = Vec::new();
    for turn in 0..3 {
        let is_wanted = |(i, _): &(usize, _)| match turn {
            0 => *i == 0,
            _ => by.chance(40, 100),
        };
        let wanted = all.iter().copied().enumerate().filter(is_wanted);
        let wanted: Vec<&str> = wanted.map(|(_, name)| name).collect();
        let (mut declares, mut calls) = (String::new(), String::new());
        for name in &wanted {
            declares += &format!("int {name}(int); ");
            calls += &format!("printf(\"{name} %d\\n\", {name}(5)); ");
        }
        let main = format!(
            "#include <cstdio>\nextern \"C\" {{ extern int done; {declares}}}\nint main() {{ {calls}printf(\"done %d\\n\", done); }}\n"
        );
        let main = dir.object("main.cpp", &main);
        let says = |with: &Path| {
            let program = dir.file("program");
            let objects = [&*main, with];
            run(Command::new("c++").args(objects).arg("-o").arg(&program));
            let said = run(&mut Command::new(&program));
            let (values, done) = said.split_once("done ").unwrap();
            (values.to_string(), done.trim().parse::<u32>().unwrap())
        };
        let (by_linker, _) = says(&archive);
        let (by_parts, done) = says(&taken(&dir, &library, &[&*wanted, &["done"]].concat()));
        if by_linker != by_parts {
            wrong.push(format!(
                "{wanted:?}: {by_parts:?}, by the linker {by_linker:?}"
            ));
        }
        // (the first object is no file of the library's)
        let does_first = |f: &usize| *f > 0 && texts[*f - 1].contains("} first;");
        let has_to = asked_for(&objects, &wanted);
        let has_to = has_to.iter().filter(|f| does_first(f));
        let has_to = has_to.fold(0, |all, f| all | 1 << (f - 1));
        if has_to & !done != 0 {
            wrong.push(format!("{wanted:?}: the files {has_to:b} are asked for, and {done:b} did what they do first"));
        }
    }
    wrong
        .iter()
        .map(|its| format!("library {case}: {its}"))
        .collect()
}

/// spec 035 FR51: the values are the linker's, and no file's first thing is missing that the code asks for.
#[test]
fn any_library_in_parts_gives_what_a_linker_gives() {
    let (next, wrong) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    let cases: Vec<u64> = (1..=MANY).chain(ONCE_WRONG).collect();
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    slean_base::sync::scope(|s| {
        for _ in 0..threads.min(16) {
            s.spawn(|| {
                while let Some(case) = cases.get(next.fetch_add(1, Relaxed)) {
                    let its = one(*case);
                    wrong.lock().unwrap().extend(its);
                }
            });
        }
    });
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
