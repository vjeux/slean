//! The walk over the modules below another one (Lake's `fetchTransImportArts`, `src/lake/Lake/Build/Module.lean`), over what the
//! build's jobs said of each module once, kept flat (spec 031 FR143).
//!
//! Before each module is built, Lake walks all modules below it and asks the build's store for two jobs of each, its imports and
//! its files. What a job that's done said doesn't change, and a module in the middle of a large library has thousands below it. So
//! the walk goes by numbers, from a module to those that it imports, and asks a job where nobody has before. That it goes the same
//! way and comes to the same end is proved in proofs/WalkBelow.lean.

#![forbid(unsafe_code)]

use crate::build::infos;
use crate::build::job_m::Store;
use crate::build::module_imports::{Roots, SharedModKey};
use crate::build::native_slean::{Named, Names, names_of};
use crate::build::nobodys;
use lean_obj::external::{ExternalClass, ExternalValue};
use lean_obj::{LArray, LString, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::OLeanLevel;
use slean_base::sync::{Arc, LazyLock, Mutex, OnceLock};
use slean_ir::code::FnSlots;
use slean_pack::changes::View;
use slean_rt::containers::tree_map::raw as tree;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::path::Path;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn log_len(log: &Obj) -> usize {
    LArray::<Obj>::cast_ref(log).len()
}

/// What a module's jobs said, each once it was done.
struct Module {
    module: Shared<Obj>,
    /// Its name's number: two packages may have one of the same name, and the walk goes by names.
    name: u32,
    /// Its name, by its hash.
    hash: u64,
    /// Whether it's the root of an executable ([`Roots`]).
    is_root: bool,
    imports: OnceLock<Vec<Import>>,
    files: OnceLock<Files>,
}

/// One of a module's imports.
#[derive(Clone)]
struct Import {
    of: Of,
    all: bool,
    exported: bool,
    meta: bool,
}

#[derive(Clone)]
enum Of {
    Module(u32),
    /// One that nothing in the workspace builds ([`nobodys`]).
    Nobodys(Shared<Name>),
}

/// The files that an importer is given of a module (`ImportArtifacts`): for an `import`, and for an `import all`.
#[derive(Clone)]
struct Files {
    plain: (Shared<Obj>, u8),
    all: (Shared<Obj>, u8),
    /// The pack that they're in, if they're in one that this build's traces name.
    named: Option<Arc<Named>>,
    /// [`reads_back`], of both.
    read_back: bool,
}

/// spec 017 FR102: whether `lean` finds the name `n` in a text that says it, and not another one or none. (Lean refuses a name with a `»`, and reads `«a.b»._hyg` as `a.b._hyg`.)
pub(crate) fn name_reads_back(n: &Name) -> bool {
    use lean_types::derive::{FromJson as _, JsonRt as _};
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    use slean_lean::data::derive_rt::Rt;
    let text = Rt::name_to_string(n);
    // (bytes that are no text are written as some)
    text.is_text() && Name::from_json::<Rt>(&Json::str(text)).is_ok_and(|read| read == *n)
}

/// The same of a module `name` and its files `arts` in a setup (`ImportArtifacts`).
pub(crate) fn reads_back(name: &Obj, arts: &Obj) -> bool {
    let files = LArray::<LArray<LString>>::cast_ref(arts).iter();
    let mut files = files.flat_map(|files| files.iter());
    name_reads_back(Name::cast_ref(name)) && files.all(LString::is_text)
}

/// The pack that the files `arts` are in (`ImportArtifacts`), if this build's traces name it.
fn named_by(names: &Names, arts: &Obj) -> Option<Arc<Named>> {
    let files = LArray::<Obj>::cast_ref(arts).get(0)?;
    let first = LArray::<Obj>::cast_ref(files).get(0)?;
    names.at(Path::new(LString::cast_ref(first).as_str()))
}

/// What the walk knows of a name: that it has files of it, whether the server's and the private part are among them, and which visits
/// there were (`allVisited`, `metaVisited`).
const THERE: u8 = 1;
const SERVER: u8 = 2;
const PRIVATE: u8 = 4;
const ALL_VISITED: u8 = 8;
const META_VISITED: u8 = 16;

/// [`THERE`], [`SERVER`] and [`PRIVATE`] of the files `arts` (`arts.toArrays[0]?.bind (·[i]?)` for the second and the third).
fn parts_of(arts: &Obj) -> u8 {
    let olean = LArray::<Obj>::cast_ref(arts).get(0);
    let n = olean.map_or(0, |a| LArray::<Obj>::cast_ref(a).len());
    THERE | if n > 1 { SERVER } else { 0 } | if n > 2 { PRIVATE } else { 0 }
}

/// What the jobs of a build said, kept in its store ([`crate::build::fetch::kept_in`]).
#[derive(Default)]
struct Table {
    modules: FnSlots<OnceLock<Module>>,
    numbers: Mutex<Numbers>,
}

impl ExternalValue for Table {}

fn class() -> ExternalClass<Table> {
    static CLASS: LazyLock<ExternalClass<Table>> = LazyLock::new(ExternalClass::of);
    *CLASS
}

#[derive(Default)]
struct Numbers {
    /// By the package's key, the module's name and its library's. (The store has a job by the first two. The last says whether it's an
    /// executable's root.)
    modules: BTreeMap<[SharedModKey; 3], u32>,
    names: BTreeMap<SharedModKey, u32>,
}

impl Numbers {
    fn name(&mut self, name: SharedModKey) -> u32 {
        let next = self.names.len() as u32;
        *self.names.entry(name).or_insert(next)
    }
}

impl Table {
    fn numbers<R>(&self, f: impl FnOnce(&mut Numbers) -> R) -> R {
        f(&mut self.numbers.lock().unwrap_or_else(|e| e.into_inner()))
    }

    /// The number of the module `m`, given to it when it has none.
    fn number(&self, m: &Obj) -> u32 {
        let (lib, name) = (field(m, 0), field(m, 1));
        let key = [field(field(lib, 0), 2), name, field(lib, 1)];
        let key = key.map(|n| SharedModKey::of(Name::cast_ref(n)));
        self.numbers(|n| {
            if let Some(&at) = n.modules.get(&key) {
                return at;
            }
            let at = n.modules.len() as u32;
            let new = Module {
                module: Shared::new(m.clone()),
                name: n.name(SharedModKey::of(Name::cast_ref(name))),
                hash: slean_rt::containers::name::hash_of(name),
                is_root: crate::config::config_target::is_a_root(m),
                imports: OnceLock::new(),
                files: OnceLock::new(),
            };
            // (there before its number is told)
            let _ = self.modules.slot(at).set(new);
            n.modules.insert(key, at);
            at
        })
    }

    fn module(&self, at: u32) -> &Module {
        let module = self.modules.get(at).and_then(OnceLock::get);
        module.expect("a number is a module's")
    }

    /// The imports of a `ModuleInput`.
    fn imports(&self, input: &Obj) -> Vec<Import> {
        let all = LArray::<Obj>::cast_ref(field(input, 3)).iter();
        let import = |imp: &Obj| {
            let c = field(imp, 0).ctor().expect("an Import");
            let of = match LOption::<Obj>::cast_ref(field(imp, 1)).get() {
                Some(m) => Of::Module(self.number(m)),
                None => Of::Nobodys(Shared::new(Name::cast_ref(c.field(0)).clone())),
            };
            let (all, exported, meta) = (c.u8(0) != 0, c.u8(1) != 0, c.u8(2) != 0);
            Import {
                of,
                all,
                exported,
                meta,
            }
        };
        all.map(import).collect()
    }
}

/// `fetchTransImportArts`' `TransImportEntry`.
struct Entry {
    m: u32,
    import_all: bool,
    needs_meta: bool,
}

/// What asks the build's index for a job and waits for it: its value and the log, or the failure.
pub(crate) type Asks<'a> = &'a dyn Fn(Obj, Obj) -> Result<(Obj, Obj), Obj>;

struct Walk<'a> {
    table: &'a Table,
    /// Whether what the jobs say is kept: a lakefile's own facet of one of these names is asked each time, as Lake does.
    keeps: bool,
    asks: Asks<'a>,
    level: OLeanLevel,
    ws: &'a Obj,
    /// spec 031 FR138: an import that nobody builds is none of the modules, and may bring some.
    nobodys: nobodys::Below,
    /// The build's.
    names: &'a Names,
    q: Vec<Entry>,
    /// By a name's number.
    known: Vec<u8>,
}

impl<'a> Walk<'a> {
    /// What the job `info` said, as `kept` has it, else made of its value by `of`. What it logged is said again to each who asks, so
    /// one that logged something is asked again.
    fn said<T: Clone>(
        &self,
        kept: &'a OnceLock<T>,
        info: impl FnOnce() -> Obj,
        of: impl FnOnce(&Obj) -> T,
        log: Obj,
    ) -> Result<(Cow<'a, T>, Obj), Obj> {
        if let Some(said) = kept.get() {
            return Ok((Cow::Borrowed(said), log));
        }
        let before = log_len(&log);
        let (value, log) = (self.asks)(info(), log)?;
        if self.keeps && log_len(&log) == before {
            // (one thread makes it, and who comes meanwhile waits for that. All that are walked at once have the same modules below them, in the same order: they
            // all numbered the same imports at the same moment, each of these under one lock.)
            return Ok((Cow::Borrowed(kept.get_or_init(|| of(&value))), log));
        }
        Ok((Cow::Owned(of(&value)), log))
    }

    fn known(&mut self, name: u32) -> &mut u8 {
        let at = name as usize;
        if at >= self.known.len() {
            self.known.resize((at + 1).next_power_of_two(), 0);
        }
        &mut self.known[at]
    }

    /// `enqueue importAll needsMeta input q` of the module `m`: its imports, right to left, that are reachable (exported, or under
    /// `import all`), needed as meta, or loaded at a level above `.exported`. What nobody builds has none, and the modules that come with it are taken whole.
    fn enqueue(
        &mut self,
        m: u32,
        import_all: bool,
        needs_meta: bool,
        log: Obj,
    ) -> Result<Obj, Obj> {
        let (table, ws) = (self.table, (self.ws, self.names));
        let module = table.module(m);
        let its = || module.module.get().clone();
        let input = || infos::input(its());
        let (imports, mut log) = self.said(&module.imports, input, |v| table.imports(v), log)?;
        for imp in imports.iter().rev() {
            let reachable = import_all || imp.exported;
            let meta = needs_meta || (reachable && imp.meta);
            if !(reachable || meta || self.level != OLeanLevel::Exported) {
                continue;
            }
            match &imp.of {
                &Of::Module(m) => self.q.push(Entry {
                    m,
                    import_all: self.level == OLeanLevel::Private || (import_all && imp.all),
                    needs_meta: meta,
                }),
                Of::Nobodys(name) => {
                    let file = || {
                        let file = crate::config::module::module_rel_lean_file(its());
                        lean_types::init::system::file_path::FilePathApi::to_string(&file)
                            .as_str()
                            .to_string()
                    };
                    let brought = self.nobodys.modules(name.get(), file, ws, &mut log)?;
                    self.q.extend(brought.iter().map(|m| Entry {
                        m: table.number(m),
                        import_all: true,
                        needs_meta: true,
                    }));
                }
            }
        }
        Ok(log)
    }
}

/// What a walk over the modules below another one begins with, and whom it asks: the module's imports `direct_imports`, their files
/// `direct_arts`, and the level at which Lean loads them; `asks` asks the index of the build whose store is `store`, and `keeps` says
/// whether both facets that it's asked for are Lake's own.
pub(crate) struct From<'a> {
    pub(crate) roots: Roots,
    pub(crate) importer: &'a str,
    pub(crate) direct_imports: &'a LArray<Obj>,
    pub(crate) direct_arts: Obj,
    pub(crate) level: OLeanLevel,
    pub(crate) asks: Asks<'a>,
    pub(crate) keeps: bool,
    pub(crate) store: &'a Store,
    pub(crate) ctx: &'a Obj,
}

/// The table of the build whose store is `store`, in its object.
fn table_of(store: &Store) -> Obj {
    crate::build::fetch::kept_in(store, "below", || class().wrap(Table::default()))
}

/// `fetchTransImportArts directImports directArts level` within a port (v4.37): the direct
/// artifacts extended with every transitively reachable module's import artifacts (all of them
/// under `import all` or when already private), meta and all visits tracked apart. And whether all of them read back ([`reads_back`]).
pub(crate) fn trans_import_arts(from: From<'_>, log: Obj) -> Result<((Obj, bool), Obj), Obj> {
    let cmp = |a: &Obj, b: &Obj| {
        slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
    };
    let (kept, mut s) = (table_of(from.store), from.direct_arts.clone());
    let mut read_back = tree::foldl(&s, true, |all, name, arts| all && reads_back(name, arts));
    let table = class().get(&kept).expect("a table");
    let log = visit_below(table, from, log, |m, files, all| {
        let (arts, _) = if all { &files.all } else { &files.plain };
        read_back &= files.read_back;
        let name = field(table.module(m).module.get(), 1).clone();
        let before = std::mem::replace(&mut s, Obj::boxed(0));
        s = tree::insert(&cmp, before, name, arts.get().clone());
    })?;
    Ok(((s, read_back), log))
}

/// The packs that a module is given: what [`trans_import_arts`] puts into its setup, without that.
///
/// Whether a module runs again is asked of each module above one that changed, on all threads at once, and each has thousands below it. So
/// nothing here takes a lock or counts who holds an object, but for the direct imports.
pub(crate) struct Below {
    /// The object of the build's [`Table`].
    table: Obj,
    /// In the order of the modules' names' hashes.
    rows: Vec<Row<At>>,
}

/// One of the modules that a module is given, or Lean's own library, as `lean` gets it. `pack`: the one that it's in, or where that's found.
#[derive(Clone, Copy)]
pub(crate) struct Row<P> {
    /// The module's name, by its hash; 0 for the library.
    pub(crate) module: u64,
    pub(crate) view: View,
    pub(crate) pack: P,
}

enum At {
    /// The pack of the module's [`Files`].
    Module(u32),
    /// A direct import's.
    Direct(Arc<Named>),
}

impl Below {
    /// The modules, each with its pack.
    pub(crate) fn rows(&self) -> impl Iterator<Item = Row<&Arc<Named>>> + Clone {
        let table = class().get(&self.table).expect("a table");
        self.rows.iter().map(|row| {
            let pack = match &row.pack {
                At::Direct(named) => named,
                At::Module(m) => {
                    let files = table.module(*m).files.get();
                    let named = files.and_then(|files| files.named.as_ref());
                    named.expect("a row is made of a module whose pack is known")
                }
            };
            Row {
                module: row.module,
                view: row.view,
                pack,
            }
        })
    }
}

/// The packs that Lake would give the module that `from` is of. None where one of the modules is no pack that this build's traces name, or where a
/// job had something to say, which only the setup itself can say again.
pub(crate) fn packs_below(from: From<'_>) -> Result<Option<Below>, Obj> {
    let (kept, names) = (table_of(from.store), names_of(from.store));
    let table = class().get(&kept).expect("a table");
    let view = |has: u8| {
        // (with the private part it gets all of them: `ImportArtifacts.oleanParts`)
        if has & PRIVATE != 0 {
            View::All
        } else {
            View::Plain
        }
    };
    let direct = |mut all: Vec<Option<(u32, Row<At>)>>, name: &Obj, arts: &Obj| {
        let key = SharedModKey::of(Name::cast_ref(name));
        let row = named_by(&names, arts).map(|named| {
            let row = Row {
                module: slean_rt::containers::name::hash_of(name),
                view: view(parts_of(arts)),
                pack: At::Direct(named),
            };
            (table.numbers(|n| n.name(key)), row)
        });
        all.push(row);
        all
    };
    let mut rows = tree::foldl(&from.direct_arts, Vec::new(), direct);
    let log = visit_below(
        table,
        from,
        LArray::<Obj>::new().into_obj(),
        |m, files, all| {
            let module = table.module(m);
            let (_, has) = if all { &files.all } else { &files.plain };
            // (what isn't kept was made for this walk alone)
            let is_kept = module
                .files
                .get()
                .is_some_and(|files| files.named.is_some());
            let row = || Row {
                module: module.hash,
                view: view(*has),
                pack: At::Module(m),
            };
            rows.push(is_kept.then(|| (module.name, row())));
        },
    )?;
    let Some(rows) = rows.into_iter().collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    if log_len(&log) > 0 {
        return Ok(None);
    }
    // (of a module that got wider on the way, or of two of one name, the last is given)
    let mut seen: Vec<bool> = Vec::new();
    let mut rows: Vec<Row<At>> = (rows.into_iter().rev())
        .filter_map(|(name, row)| {
            let name = name as usize;
            if name >= seen.len() {
                seen.resize((name + 1).next_power_of_two(), false);
            }
            (!std::mem::replace(&mut seen[name], true)).then_some(row)
        })
        .collect();
    // order: two modules whose names have one hash come as the walk has them; where that's another way round, so is their digest, and the module runs
    rows.sort_by_key(|row| row.module);
    Ok(Some(Below { table: kept, rows }))
}

/// Walks the modules below the one that `from` is of, as Lake does, and gives `put` each that Lake's walk puts into the setup, in this order: the
/// module's number, its files, and whether it's all of them.
fn visit_below(
    table: &Table,
    from: From<'_>,
    log: Obj,
    mut put: impl FnMut(u32, &Files, bool),
) -> Result<Obj, Obj> {
    let From {
        mut roots,
        importer,
        direct_imports,
        direct_arts,
        level,
        asks,
        keeps,
        store,
        ctx,
    } = from;
    let ws = field(ctx, 1);
    let names = names_of(store);
    let mut walk = Walk {
        table,
        keeps,
        asks,
        level,
        ws,
        nobodys: nobodys::Below::default(),
        names: &names,
        q: Vec::new(),
        known: Vec::new(),
    };
    let mut log = log;
    let mut direct = Vec::new();
    for imp in direct_imports.iter() {
        let ic = field(imp, 0).ctor().expect("an Import");
        let (import_all, is_meta) = (level == OLeanLevel::Private || ic.u8(0) != 0, ic.u8(2) != 0);
        match LOption::<Obj>::cast_ref(field(imp, 1)).get() {
            Some(m) => direct.push((table.number(m), import_all, is_meta)),
            None => {
                let name = Name::cast_ref(ic.field(0));
                let brought =
                    walk.nobodys
                        .modules(name, || importer.to_owned(), (ws, &*names), &mut log)?;
                direct.extend(brought.iter().map(|m| (table.number(m), true, true)));
            }
        }
    }
    for &(m, import_all, is_meta) in direct.iter().rev() {
        log = walk.enqueue(m, import_all, is_meta, log)?;
    }
    let there = tree::foldl(&direct_arts, Vec::new(), |mut all, name, arts| {
        all.push((SharedModKey::of(Name::cast_ref(name)), parts_of(arts)));
        all
    });
    for (name, has) in there {
        *walk.known(table.numbers(|n| n.name(name))) = has;
    }
    let mut root = |m: &Module, log| match m.is_root {
        true => roots.with(m.module.get(), log),
        false => Ok(log),
    };
    for (m, ..) in &direct {
        log = root(table.module(*m), log)?;
    }
    while let Some(Entry {
        m,
        import_all,
        needs_meta,
    }) = walk.q.pop()
    {
        let module = table.module(m);
        log = root(module, log)?;
        let known = walk.known(module.name);
        let new_visit = |asked: bool, visited: u8| asked && *known & visited == 0;
        let widens = new_visit(import_all, ALL_VISITED) || new_visit(needs_meta, META_VISITED);
        if *known & THERE != 0 && !(*known & SERVER != 0 && widens) {
            continue;
        }
        *known |=
            if import_all { ALL_VISITED } else { 0 } | if needs_meta { META_VISITED } else { 0 };
        let want_all = *known & (ALL_VISITED | PRIVATE) != 0;
        let info = || infos::module_meta_export_info(module.module.get().clone());
        let of = |info: &Obj| {
            let with = |arts: &Obj| (Shared::new(arts.clone()), parts_of(arts));
            let (plain, all) = (field(field(info, 0), 1), field(info, 3));
            let name = field(module.module.get(), 1);
            Files {
                plain: with(plain),
                all: with(all),
                named: named_by(&names, all),
                read_back: [plain, all].iter().all(|arts| reads_back(name, arts)),
            }
        };
        let (files, l) = walk.said(&module.files, info, of, log)?;
        let (_, has) = if want_all { &files.all } else { &files.plain };
        let known = walk.known(module.name);
        *known = *known & (ALL_VISITED | META_VISITED) | has;
        put(m, &files, want_all);
        log = walk.enqueue(m, import_all, needs_meta, l)?;
    }
    Ok(log)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::elog::{INFO, Log};
    use lean_obj::LString;
    use lean_types::init::prelude::NameApi;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    fn name(s: &str) -> Obj {
        Name::str(Name::anonymous(), LString::new(s)).into_obj()
    }

    /// The module `m` of the library `lib`, which has roots, of the package whose key is `pkg`, as far as the table looks at it.
    fn module(pkg: &str, lib: &str, m: &str) -> Obj {
        let new = |fields: Vec<Obj>| Obj::new_ctor_from(0, fields, &[]);
        let mut package = vec![Obj::boxed(0); 25];
        package[2] = name(pkg);
        package[16] = Obj::boxed(1);
        let config = new(vec![
            Obj::boxed(0),
            Obj::boxed(0),
            LArray::from_vec(vec![name("a root")]).into_obj(),
        ]);
        let lib = new(vec![new(package), name(lib), config]);
        new(vec![lib, name(m)])
    }

    /// spec 017 FR102: which names Lean reads from their own text as they are (stock Lean 4.36.0's `n.toString.toName == n`, asked by hand; `[anonymous]` is the anonymous name's).
    #[test]
    fn a_name_is_read_back_or_not() {
        let of = |parts: &[&str]| {
            let with = |n, part: &&str| Name::str(n, LString::new(part));
            parts.iter().fold(Name::anonymous(), with)
        };
        let all: [(&[&str], bool); 10] = [
            (&[], true),
            (&["Mathlib", "Order", "Basic"], true),
            (&["A", "a b"], true),
            (&["A", "b.c"], true),
            (&["A", ""], true),
            (&["[anonymous]"], true),
            (&["_"], true),
            (&["Odd", "a»b"], false),
            (&["a.b", "_hyg"], false),
            (&["#a"], false),
        ];
        for (parts, is) in all {
            assert_eq!(name_reads_back(&of(parts)), is, "{parts:?}");
        }
        let three = Name::num(of(&["a"]), lean_obj::Nat::small(3));
        assert!(name_reads_back(&three));
        let no_text = Name::str(of(&["a"]), LString::from_bytes(b"\xff"));
        assert!(!name_reads_back(&no_text));
    }

    /// spec 031 FR143: a number is one module's for good. Two packages' modules of one name are two, with one number for the name; what
    /// a library and an executable have of one name are two, too.
    #[test]
    fn a_number_is_one_module_s() {
        let table = Table::default();
        let all = [
            ("a", "L", "M"),
            ("b", "L", "M"),
            ("a", "exe", "M"),
            ("a", "L", "N"),
        ];
        let numbers = || all.map(|(p, l, m)| table.number(&module(p, l, m)));
        assert_eq!(numbers(), [0, 1, 2, 3]);
        assert_eq!(numbers(), [0, 1, 2, 3], "once more");
        let its = |n| {
            let m = table.module(n);
            (
                m.name,
                lean_types::names::kept(Name::cast_ref(field(m.module.get(), 1))),
            )
        };
        let of = |n, m: &str| (n, lean_types::names::kept(Name::cast_ref(&name(m))));
        assert_eq!(
            [0, 1, 2, 3].map(its),
            [of(0, "M"), of(0, "M"), of(0, "M"), of(1, "N")]
        );
    }

    /// spec 031 FR143: many threads come to a module at the same moment, as those do whose modules have the same ones below them: one of them makes what's kept of what its
    /// job said, and each has that.
    #[test]
    fn what_a_job_said_is_made_once() {
        const ASKERS: usize = 8;
        let (table, kept, made) = (Table::default(), OnceLock::new(), AtomicUsize::new(0));
        let all_here = std::sync::Barrier::new(ASKERS);
        let said = || {
            // (all have asked before anybody makes it)
            let asks = |_: Obj, log: Obj| {
                all_here.wait();
                Ok((Obj::boxed(7), log))
            };
            let ws = Obj::boxed(0);
            let walk = Walk {
                table: &table,
                keeps: true,
                asks: &asks,
                level: OLeanLevel::Exported,
                ws: &ws,
                nobodys: nobodys::Below::default(),
                names: &Names::default(),
                q: Vec::new(),
                known: Vec::new(),
            };
            let of = |v: &Obj| {
                std::thread::sleep(std::time::Duration::from_millis(20));
                (made.fetch_add(1, Relaxed), v.unbox())
            };
            let log = LArray::<Obj>::new().into_obj();
            let said = walk.said(&kept, || Obj::boxed(0), of, log);
            said.ok().map(|(v, _)| *v)
        };
        let all = slean_base::sync::scope(|s| {
            let all: Vec<_> = (0..ASKERS).map(|_| s.spawn(said)).collect();
            all.into_iter()
                .map(|t| t.join().unwrap())
                .collect::<Vec<_>>()
        });
        assert_eq!(all, [Some((0, Some(7))); ASKERS]);
        // (they'd have one value, too, where each had made it and all took the first)
        assert_eq!(made.load(Relaxed), 1);
    }

    /// spec 031 FR143: a job is asked until it has said something without logging. One that logs is asked by each importer, whose log
    /// its lines go into; one that fails is asked again; and a lakefile's own facet of the name is asked each time.
    #[test]
    fn what_a_job_said_with_a_line_is_said_again() {
        let table = Table::default();
        let asked = AtomicUsize::new(0);
        let count = |keeps: bool, says: &dyn Fn(usize, &mut Log) -> bool| {
            asked.store(0, Relaxed);
            let kept = OnceLock::new();
            let asks = |_: Obj, log: Obj| {
                let mut log = Log::of(log);
                let ok = says(asked.fetch_add(1, Relaxed), &mut log);
                let value = Obj::boxed(7);
                match ok {
                    true => Ok((value, log.take())),
                    false => Err(value),
                }
            };
            let ws = Obj::boxed(0);
            let walk = Walk {
                table: &table,
                keeps,
                asks: &asks,
                level: OLeanLevel::Exported,
                ws: &ws,
                nobodys: nobodys::Below::default(),
                names: &Names::default(),
                q: Vec::new(),
                known: Vec::new(),
            };
            let said = [0, 1, 2].map(|_| {
                let log = LArray::<Obj>::new().into_obj();
                let said = walk.said(&kept, || Obj::boxed(0), |v| v.is_scalar(), log);
                said.ok().map(|(v, log)| (*v, log_len(&log)))
            });
            (said, asked.load(Relaxed))
        };
        let right = Some((true, 0));
        assert_eq!(count(true, &|_, _| true), ([right; 3], 1));
        assert_eq!(count(false, &|_, _| true), ([right; 3], 3));
        let with_a_line = Some((true, 1));
        let line = |_, log: &mut Log| {
            log.push(INFO, "a line");
            true
        };
        assert_eq!(count(true, &line), ([with_a_line; 3], 3));
        assert_eq!(count(true, &|n, _| n > 0), ([None, right, right], 2));
    }
}
