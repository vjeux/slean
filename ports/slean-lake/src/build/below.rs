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
use crate::build::nobodys;
use lean_obj::external::{ExternalClass, ExternalValue};
use lean_obj::{LArray, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::OLeanLevel;
use slean_base::sync::{LazyLock, Mutex, OnceLock};
use slean_ir::code::FnSlots;
use slean_rt::containers::tree_map::raw as tree;
use std::borrow::Cow;
use std::collections::BTreeMap;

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
        let said = of(&value);
        if self.keeps && log_len(&log) == before {
            return Ok((Cow::Borrowed(kept.get_or_init(|| said)), log));
        }
        Ok((Cow::Owned(said), log))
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
        let (table, ws) = (self.table, self.ws);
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

/// `fetchTransImportArts directImports directArts level` within a port (v4.37): the direct
/// artifacts extended with every transitively reachable module's import artifacts (all of them
/// under `import all` or when already private), meta and all visits tracked apart. `asks` asks the index of the build whose store is
/// `store`, and `keeps` says whether both facets that it's asked for are Lake's own.
#[allow(clippy::too_many_arguments)]
pub(crate) fn trans_import_arts(
    mut roots: Roots,
    importer: &str,
    direct_imports: &LArray<Obj>,
    direct_arts: Obj,
    level: OLeanLevel,
    asks: Asks<'_>,
    keeps: bool,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Result<(Obj, Obj), Obj> {
    let class = class();
    let kept = crate::build::fetch::kept_in(store, "below", || class.wrap(Table::default()));
    let (table, ws) = (class.get(&kept).expect("a table"), field(ctx, 1));
    let mut walk = Walk {
        table,
        keeps,
        asks,
        level,
        ws,
        nobodys: nobodys::Below::default(),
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
                let brought = walk
                    .nobodys
                    .modules(name, || importer.to_owned(), ws, &mut log)?;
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
    let cmp = |a: &Obj, b: &Obj| {
        slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
    };
    let mut s = direct_arts;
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
            Files {
                plain: with(field(field(info, 0), 1)),
                all: with(field(info, 3)),
            }
        };
        let (files, l) = walk.said(&module.files, info, of, log)?;
        let (arts, has) = if want_all { &files.all } else { &files.plain };
        let known = walk.known(module.name);
        *known = *known & (ALL_VISITED | META_VISITED) | has;
        let name = field(module.module.get(), 1).clone();
        s = tree::insert(&cmp, s, name, arts.get().clone());
        log = walk.enqueue(m, import_all, needs_meta, l)?;
    }
    Ok((s, log))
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
