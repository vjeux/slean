//! The C entry points of Lean's interpreter (`src/library/ir_interpreter.cpp`, Lean v4.36.0), so
//! that a binary linking Lean's compiled frontend can use slean-ir instead of the C++
//! interpreter: `lean_eval_const`, `lean_eval_main`, `lean_run_init` and `lean_run_mod_init_core`;
//! and, in [`dynlib`], `Lean.Dynlib`'s (`src/library/dynlib.cpp`): loading a shared library and
//! running a symbol of it as a module initializer.
//!
//! [`LeanEnv`] answers the interpreter's questions about a Lean `Environment` object by calling
//! the same `@[export]`ed Lean functions as the C++ interpreter (their ports), with objects
//! as lean-obj handles. Code compiled from persistent (imported) IR declarations is shared by all
//! environments; code of the current module's declarations lives as long as its `LeanEnv`. The
//! raw boundary with the interpreter core (the entry points' arguments and results, closure
//! contexts and stub declarations) is the few audited blocks left.
pub mod dynlib;

use slean_base::sync::{Arc, OnceLock, RwLock};

// spec 004 FR54: the unit tests link Lean's CaDiCaL bindings, which slean-lean calls.
#[cfg(test)]
use slean_cadical as _;

use lean_obj::ffi::{as_raw, into_raw};
use lean_obj::{LArray, LString, Nat, Obj as LObj, Shared, Value};
use lean_types::init::prelude::Name as LName;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;

use lean_types::prelude::*;
use slean_ir::abi::{self, Obj};
use slean_ir::code::{
    ALONE, ByAddr, ByImports, Code, FnId, FxMap, FxSet, HERE, RENAME, Scope, SeenModule, World,
    intern, intern_beside, intern_in, name_of, scoped,
};
use slean_ir::decode::{Decoder, LiveObj};
use slean_ir::interp::{
    self, Env, Interp, Kind, SharedEnv, catch, run_boxed, type_returns_uint32, with_interpreter,
};
use slean_ir::library::Library;
use slean_ir::name::{Comp, Name};
use slean_pack::raw::Key as PackKey;

/// A lean-obj object pointer as the interpreter's (`abi::Obj`, the same layout).
fn raw<T: Value>(v: &T) -> Obj {
    as_raw(v) as Obj
}

/// lean-obj's object pointer type.
type RawLean = *mut lean_obj::ffi::lean_object;

/// Whether `o` is persistent (imported, or marked so): never freed, reference-count free.
fn is_persistent(o: &LObj) -> bool {
    // SAFETY: reading the header of a live object.
    !o.is_scalar() && unsafe { abi::lean_is_persistent(raw(o)) }
}

/// The bytes of the string object `s` (borrowed for as long as `s`).
fn str_bytes(s: &LObj) -> &[u8] {
    // SAFETY: a live string object (a name component), read while `s` is borrowed.
    unsafe { abi::lean_string_bytes(raw(s)) }
}

/// Persistent Lean `Name` objects of function ids. A name is made from the object of its longest
/// proper prefix when that was made already, one constructor for the last component (spec 015
/// FR34: a constant's closed terms, `c._closed_<i>`, are named after it, and each one the
/// interpreter loads is looked up by its name). They are slean's own objects: a name object of an
/// imported module's region is released with the region (`CompactedRegion.free`).
fn name_obj(f: FnId) -> LName {
    // By function id, read without a lock (spec 015 FR34: every lookup of a function the
    // interpreter resolves asks for its name, from every thread).
    static C: OnceLock<slean_ir::code::FnSlots<lean_obj::PersistentCell<LName>>> = OnceLock::new();
    let c = C.get_or_init(Default::default);
    let known = |g: FnId| c.get(g).and_then(|s| s.get()).map(|p| p.to_owned());
    if let Some(n) = known(f) {
        return n;
    }
    let name = name_of(f);
    let comps = name.comps();
    let parent = comps
        .len()
        .checked_sub(1)
        .filter(|&k| k > 0)
        .and_then(|k| slean_ir::code::interned(&Name::from_comps(comps[..k].to_vec())))
        .and_then(known);
    let n = match parent {
        Some(p) => lean_name_from(p, &comps[comps.len() - 1..]),
        None => lean_name_from(Value::from_obj(LObj::boxed(0)), comps),
    };
    // A scalar (the anonymous name) is persistent too.
    match (c.slot(f), lean_obj::Persistent::of(&n)) {
        (Some(s), Some(p)) => s.set(p).to_owned(),
        _ => n,
    }
}

/// A new persistent Lean `Name`: `base` (persistent, or anonymous) extended by `comps`. Lean's C++
/// interpreter passes the IR's own name objects to the environment queries, so building these is
/// not counted in heartbeats.
fn lean_name_from(base: LName, comps: &[Comp]) -> LName {
    abi::without_heartbeats(|| {
        let mut o = base;
        // Lean's constructors compute the cached hash.
        for c in comps {
            o = match c {
                Comp::Str(s) => {
                    slean_init::core_data::init::prelude::name_mk_str(o, LString::new(s))
                }
                Comp::Num(i) => {
                    slean_init::core_data::init::prelude::name_mk_num(o, Nat::small(*i as usize))
                }
            };
        }
        if !o.as_obj().is_scalar() {
            // SAFETY: an object this function owns, made immortal.
            unsafe { abi::lean_mark_persistent(raw(&o)) };
        }
        o
    })
}

/// The name of the (borrowed) Lean `Name` object `n`.
fn decode_name(n: &LObj) -> Name {
    Decoder::new()
        .name(LiveObj(raw(n)))
        .unwrap_or_else(|e| interp::throw(format!("decoding a name: {e}")))
}

/// Code compiled from persistent (imported) `Decl` objects, by object address and, for each, the
/// world of its module (spec 015 FR73: the object says nothing of the functions the code compiled
/// from it calls), kept until their regions are released ([`ByAddr::forgetting`]: a code holds
/// its `Decl` object, which may lie in them).
fn persistent_codes() -> &'static RwLock<ByAddr<FxMap<World, Arc<Code>>>> {
    static C: OnceLock<RwLock<ByAddr<FxMap<World, Arc<Code>>>>> = OnceLock::new();
    C.get_or_init(|| RwLock::new(ByAddr::forgetting()))
}

/// Code compiled from the other `Decl` objects (the current module's, a session's import's), by
/// object address and world as [`persistent_codes`]: each object kept alive by a reference while
/// cached, so that its address cannot be reused, emptied when it grows past [`LOCAL_CODES_MAX`],
/// and forgotten once regions are released like [`persistent_codes`]. The bound session's own (spec
/// 044 FR3), else the process's: a worker's sessions import apart, and one cache for all of them
/// was emptied by each in turn, every write waiting on the others.
/// spec 003 FR21: each `Decl` is held marked multi-threaded, since the session's other threads drop
/// it when they empty the cache.
struct LocalCodes(RwLock<ByAddr<(FxMap<World, Arc<Code>>, Shared<LObj>)>>);

impl Default for LocalCodes {
    fn default() -> Self {
        LocalCodes(RwLock::new(ByAddr::forgetting()))
    }
}

static LOCAL_CODES: lean_obj::session::SessionLocal<LocalCodes> =
    lean_obj::session::SessionLocal::new();

const LOCAL_CODES_MAX: usize = 10_000;

/// spec 015 FR36: what finding the code of a function answered, for the imports that answered it.
/// An imported declaration's IR is its module's, read from the imports, so the answer is the same
/// in every environment of those imports; a function that no import declares is the current
/// module's (or unknown) in all of them, and is looked up in the environment each time.
#[derive(Clone)]
enum Found {
    /// Declared by an imported module: its code, none when the module has no IR for it.
    Imported(Option<Arc<Code>>),
    /// Declared by no imported module.
    Local,
}

/// The most sets of imports whose answers are kept at once: a file's elaboration has one; a
/// process serving more (a server's sessions) drops them all when it meets another.
const IMPORTS_FOUND_MAX: usize = 8;

/// The answers of [`Found`] by imports ([`ByImports`]: by the address of the environments' header,
/// made by the import and shared by every environment extending it, which each set holds): the
/// bound session's own (spec 044 FR3), else the process's. A worker's sessions import apart, each
/// with a header of its own: one map of [`IMPORTS_FOUND_MAX`] sets for all of them dropped every
/// set at each session's first lookups, and its writes made the others' lookups wait (threads of a
/// worker running 48 sessions blocked in [`LeanEnv::find`]).
/// spec 003 FR21: each header is held marked multi-threaded, as the session's threads share the map.
/// With it, what the modules it lists are ([`Imports`]).
struct FoundByImports(RwLock<ByImports<(Shared<LObj>, Arc<Imports>), Found>>);

/// What the modules an environment imports are, by their index.
struct Imports {
    /// spec 015 FR73: their worlds.
    worlds: Vec<World>,
    /// spec 015 FR74: whose functions the names in each one's bodies are: Lean's own library's
    /// ([`LeanEnv::library_modules`]), or those of the environment.
    scopes: Vec<Scope>,
    /// spec 015 FR73: whether one has a name that is another's ([`slean_ir::code::Taken`]).
    taken: bool,
    /// spec 015 FR74: the pack the library was read from, its path and content id; `None` where it
    /// is in none.
    pack: Option<(Arc<std::path::Path>, PackKey)>,
    /// Their names' indices, once a module is looked up by its name ([`LeanEnv::place`]).
    places: OnceLock<FxMap<FnId, u32>>,
    /// spec 015 FR92: what each one lists as its imports, once a name needs it.
    listed: OnceLock<Vec<Listed>>,
    /// spec 015 FR92: the modules each one saw, once asked for.
    saw: slean_base::sync::Mutex<FxMap<u32, Arc<Saw>>>,
    /// spec 015 FR77: the libraries that the run which made these imports loaded in memory: their modules'
    /// functions run there. (Those of the shared libraries it loaded too run as native code.)
    library: Option<Arc<Library>>,
    /// spec 003 FR25: the objects that have each one's native code, once asked for, with the generation of
    /// the process's initializers then ([`LeanEnv::objects_of`]).
    objects: slean_base::sync::Mutex<FxMap<u32, (u64, ModuleObjects)>>,
    /// spec 003 FR25: what those of users' export definitions under, once asked for ([`LeanEnv::exports`]).
    exports: OnceLock<Exports>,
    /// spec 003 FR25: the names by which one library's code gets another function than the one meant, once asked
    /// for ([`LeanEnv::misbound`]); `None` where a loaded library cannot be read again, so nothing says what it
    /// calls.
    misbound: OnceLock<Option<slean_ir::code::FxSet<String>>>,
    /// spec 003 FR25: the functions found to call nothing by a name that is another's too
    /// ([`LeanEnv::calls_by_a_shared_name`]).
    clear: slean_base::sync::Mutex<slean_ir::code::FxSet<FnId>>,
}

/// spec 003 FR25: the names under which imported modules, but for those of Lean's library, export definitions.
#[derive(Default)]
struct Exports {
    /// The modules that export one under the name of a module's initializer, by that name.
    initializers: FxMap<String, Vec<u32>>,
    /// One of the names that any code may call something else by ([`abi::is_called_by_any`]), if any.
    anyones: Option<String>,
    /// One that is a function's of the math library ([`abi::LIBM_NATIVES`]), if any: what calls another of those
    /// may call this one, as a C compiler makes one of them of another (`roundf` of `round`).
    maths: Option<String>,
    /// Those that are another declaration's too: a second definition is exported under it, or it is a
    /// function's of a package (`lp_…`).
    shared: slean_ir::code::FxSet<String>,
    all: slean_ir::code::FxSet<String>,
}

impl Exports {
    /// Tells the log why libraries' code is not used, if some is not.
    fn log(&self) {
        if let Some(name) = &self.anyones {
            slean_base::logln!(
                "native-names",
                "a definition is exported as `{name}`: every function runs by its definition, not by its library's code"
            );
            return;
        }
        if let Some(name) = &self.maths {
            slean_base::logln!(
                "native-names",
                "a definition is exported as `{name}`: every function that calls one of the math library runs by its definition, not by its library's code"
            );
        }
        if !self.shared.is_empty() {
            let mut names: Vec<&str> = self.shared.iter().map(String::as_str).collect();
            names.sort_unstable();
            slean_base::logln!(
                "native-names",
                "`{}`: every function that calls one of that name runs by its definition, not by its library's code",
                names.join("`, `")
            );
        }
    }

    /// Whether the function with the name `c` in C may be another one where it is called.
    fn may_be_anothers(&self, c: &str) -> bool {
        self.shared.contains(c) || self.maths.is_some() && abi::LIBM_NATIVES.contains(&c)
    }
}

/// spec 003 FR25: the objects of this process with the native code of an imported module.
#[derive(Clone, Default)]
struct ModuleObjects {
    /// The one whose initializer this process runs, so that its variables are the module's.
    first: Option<abi::Object>,
    /// That one, when it is the only one. Of several, nothing says which one's functions are the module's.
    only: Option<abi::Object>,
}

/// spec 015 FR92: an imported module's own imports.
struct Listed {
    /// Whether it is a `module`, whose imports show it their public part alone.
    is_module: bool,
    imports: Vec<Listing>,
    /// Whether the environment does not have one.
    lacks: bool,
}

/// An import of a [`Listed`] module.
#[derive(Clone, Copy)]
struct Listing {
    /// The module, by its index among the environment's.
    module: u32,
    /// `import all`, `public import`, `meta import`.
    all: bool,
    public: bool,
    meta: bool,
}

/// spec 015 FR92: the modules an imported module had when it was compiled.
struct Saw {
    /// Those whose names its environment had, each with whether it had all of them ([`modules_seen`]).
    seen: FxMap<u32, bool>,
    /// All of its imports, transitively, those that its imports do not show it too.
    all: FxSet<u32>,
    /// Those of `all`, Lean's library aside, whose names this environment does not have whole.
    in_part: Vec<u32>,
    /// Whether this environment lacks one of them.
    lacks: bool,
}

/// spec 015 FR92: the modules, all of them among `listed`, whose names `importModules` gave the
/// environment the module `m` was compiled in, each with whether it gave all of them or those of its
/// public part (`Lean.importModulesCore`). A `module` sees its own imports, and of what those import the
/// `public` ones, or everything with an `import all`; of a `meta` import it has the code, whose names are
/// all there, and that of what it imports. Any other module sees everything, as with `everything`.
fn modules_seen(listed: &[Listed], m: u32, everything: bool) -> FxMap<u32, bool> {
    /// What is read of a module: its data, all of it, its code.
    #[derive(Clone, Copy, Default, PartialEq)]
    struct Read {
        data: bool,
        all: bool,
        code: bool,
    }
    fn walk(listed: &[Listed], everything: bool, m: u32, of: Read, seen: &mut FxMap<u32, Read>) {
        for i in &listed[m as usize].imports {
            let data = everything || of.data && (i.public || of.all);
            let read = Read {
                data,
                all: everything || data && of.all && i.all,
                code: of.code || data && i.meta,
            };
            let known = seen.get(&i.module).copied().unwrap_or_default();
            let now = Read {
                data: known.data || read.data,
                all: known.all || read.all,
                code: known.code || read.code,
            };
            if now != known {
                seen.insert(i.module, now);
                walk(listed, everything, i.module, now, seen);
            }
        }
    }
    let everything = everything || !listed[m as usize].is_module;
    let of = Read {
        data: true,
        all: true,
        code: false,
    };
    let mut seen = FxMap::default();
    walk(listed, everything, m, of, &mut seen);
    let whole = |i: u32, read: Read| read.all || read.code || !listed[i as usize].is_module;
    seen.into_iter().map(|(i, r)| (i, whole(i, r))).collect()
}

/// Where a function is that a body means ([`LeanEnv::whose`]).
enum Whose {
    /// In the module being elaborated, if it is anywhere.
    Here,
    /// In the imported module of this index.
    Module(u32),
    /// In Lean's own library, which no imported module shows it from.
    Library,
    /// Nowhere here, or in several modules.
    NoOnes,
}

/// spec 015 FR78: whose function a name is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    /// Lean's own library's.
    Library,
    /// The imported module's of this index.
    Module(u32),
}
impl Default for FoundByImports {
    fn default() -> Self {
        FoundByImports(RwLock::new(ByImports::new(IMPORTS_FOUND_MAX)))
    }
}

static FOUND_BY_IMPORTS: lean_obj::session::SessionLocal<FoundByImports> =
    lean_obj::session::SessionLocal::new();

/// A module as an environment imported it: its data (every constant and extension entry the
/// environment has of it, its imports) and its IR declarations (every body the interpreter runs,
/// private ones included).
type ReadModule<'a> = (
    &'a lean_types::lean::environment::ModuleData,
    &'a lean_obj::LArray<LObj>,
);

/// spec 015 FR73: for each module (`None`: one the environment lacks a part of), its version and the
/// modules it imports. Its version is where its data and its IR declarations were read from: the
/// number given to the content of a pack ([`slean_lean::env::pack_read::pack_numbers`]: odd here, as
/// no address is), else the address of the persistent object itself. `None`, and no imports, when
/// either is not known.
///
/// Every thread's first lookups in the environment of a new import come here, beside imports that
/// add to the tables read: no lock is held while another is taken.
fn seen_versions(modules: &[Option<ReadModule<'_>>]) -> Vec<(Option<(usize, usize)>, Arc<[FnId]>)> {
    use lean_types::lean::environment::ModuleDataApi as _;
    use lean_types::lean::setup::ImportApi as _;
    // What a module's data lists as its imports, by the data's address.
    static IMPORTS: OnceLock<RwLock<ByAddr<Arc<[FnId]>>>> = OnceLock::new();
    let listed = IMPORTS.get_or_init(Default::default);
    let objects: Vec<&LObj> = modules
        .iter()
        .flatten()
        .flat_map(|(data, decls)| [data.as_obj(), decls.as_obj()])
        .collect();
    let packs = slean_lean::env::pack_read::pack_numbers(&objects);
    let mut read_from = objects.iter().zip(packs).map(|(o, pack)| match pack {
        Some(n) => Some((n as usize) << 1 | 1),
        None => is_persistent(o).then(|| o.addr()),
    });
    let versions: Vec<Option<(usize, usize)>> = modules
        .iter()
        .map(|m| {
            let (_, decls) = m.as_ref()?;
            let (data, ir) = (read_from.next()?, read_from.next()?);
            // (an array of no declarations made by the import)
            Some((data?, ir.or_else(|| decls.is_empty().then_some(0))?))
        })
        .collect();
    let known: Vec<Option<Arc<[FnId]>>> = {
        let listed = listed.read().unwrap();
        let at = |m: &Option<ReadModule<'_>>| Some(m.as_ref()?.0.as_obj().addr());
        modules
            .iter()
            .zip(&versions)
            .map(|(m, v)| listed.get(v.and(at(m))?).cloned())
            .collect()
    };
    let mut listed_now = Vec::new();
    let seen = modules
        .iter()
        .zip(versions)
        .zip(known)
        .map(|((m, version), known)| {
            let imports = match (known, version.and(m.as_ref())) {
                (Some(known), _) => known,
                (None, Some((data, _))) => {
                    let names = data.imports().iter().map(|m| name_id(m.module().as_obj()));
                    let imports: Arc<[FnId]> = names.collect();
                    listed_now.push((data.as_obj().addr(), imports.clone()));
                    imports
                }
                (None, None) => Arc::default(),
            };
            (version, imports)
        })
        .collect();
    if !listed_now.is_empty() {
        let mut listed = listed.write().unwrap();
        for (at, imports) in listed_now {
            listed.insert(at, imports);
        }
    }
    seen
}

/// Interned function ids by the hash Lean caches in `Name` objects (its `hash` computed field).
fn ids_by_lean_hash() -> &'static RwLock<FxMap<u64, Vec<FnId>>> {
    static C: OnceLock<RwLock<FxMap<u64, Vec<FnId>>>> = OnceLock::new();
    C.get_or_init(Default::default)
}

/// The hash Lean caches in the name object `o` (`Name.hash`: the scalar field after the two object
/// fields of `str` and `num`, at offset 0 of the scalar area; 1723 for `anonymous`).
fn lean_name_hash(o: &LObj) -> u64 {
    o.ctor().map_or(1723, |c| c.u64(0))
}

/// Whether the name object `o` has the components `comps`, compared without allocating: `str`
/// (tag 1) and `num` (tag 2) have the prefix in field 0 and the component in field 1.
fn name_obj_eq(o: &LObj, comps: &[Comp]) -> bool {
    let mut o = o;
    for c in comps.iter().rev() {
        let Some(ctor) = o.ctor() else {
            return false;
        };
        let v = ctor.field(1);
        let same = match (ctor.tag(), c) {
            (1, Comp::Str(s)) => str_bytes(v) == s.as_bytes(),
            (2, Comp::Num(n)) => v.unbox().is_some_and(|x| x as u64 == *n),
            _ => false,
        };
        if !same {
            return false;
        }
        o = ctor.field(0);
    }
    o.is_scalar()
}

/// The function id of the (borrowed) Lean `Name` object `o`. Persistent names (those of
/// imported declarations) are cached by address; others are found by Lean's cached hash and
/// compared, and decoded only the first time their name is seen (until their regions are
/// released: [`ByAddr`]).
fn name_id(o: &LObj) -> FnId {
    static C: OnceLock<RwLock<ByAddr<FnId>>> = OnceLock::new();
    let c = C.get_or_init(Default::default);
    let persistent = is_persistent(o);
    if persistent && let Some(&f) = c.read().unwrap().get(o.addr()) {
        return f;
    }
    let h = lean_name_hash(o);
    let found = ids_by_lean_hash().read().unwrap().get(&h).and_then(|ids| {
        ids.iter()
            .copied()
            .find(|&f| name_obj_eq(o, name_of(f).comps()))
    });
    let f = match found {
        Some(f) => f,
        None => {
            let f = intern(&decode_name(o));
            ids_by_lean_hash()
                .write()
                .unwrap()
                .entry(h)
                .or_default()
                .push(f);
            f
        }
    };
    if persistent {
        c.write().unwrap().insert(o.addr(), f);
    }
    f
}

/// The name object of the `Decl` object `d` (its field 0).
fn decl_name_obj(d: &LObj) -> &LObj {
    match d.ctor() {
        Some(c) => c.field(0),
        None => interp::throw("an IR declaration that is not a constructor"),
    }
}

/// The code of the (borrowed) `Decl` object `d`: its signature now, its body when first run.
/// `known` is the function `d` was found for, whose name is its own (spec 015 FR34: decoding the
/// name object again cost a search of the interned names); `scope`, whose functions the names in its
/// body are ([`Code::scope`]).
fn lazy_code(d: &LObj, known: Option<FnId>, scope: Scope) -> Result<Code, String> {
    let name = name_of(known.unwrap_or_else(|| name_id(decl_name_obj(d))));
    let sig = Decoder::new()
        .decl_signature(LiveObj(raw(d)), Some(name))
        .map_err(|e| e.to_string())?;
    // spec 003 FR21: the body may be decoded on another thread (a compile thread's), and the closure
    // dropped there: the `Decl` crosses marked multi-threaded.
    let r = Shared::new(d.clone());
    let decl_name = sig.name.clone();
    let source: slean_ir::code::BodySource = Arc::new(move || {
        let decl = Decoder::new()
            .decl(LiveObj(raw(r.get())), Some(decl_name.clone()))
            .map_err(|e| e.to_string())?;
        slean_ir::code::compile_body(&decl, scope)
    });
    Code::lazy(
        sig.name,
        &sig.params,
        &sig.ty,
        sig.sorry_dep,
        sig.is_extern,
        sig.body_is_unreachable,
        d.addr(),
        scope,
        source,
    )
}

/// The code of the (borrowed) `Decl` object `d` in the world `world` of its module ([`HERE`] for
/// the current module's), compiling it on first use; `known` is the function it was found for, if
/// any, and `scope` its body's names' (see [`lazy_code`]).
fn decl_code(d: &LObj, known: Option<FnId>, world: World, scope: Scope) -> Arc<Code> {
    let persistent = is_persistent(d);
    let addr = d.addr();
    let found = if persistent {
        let codes = persistent_codes().read().unwrap();
        codes.get(addr).and_then(|c| c.get(&world).cloned())
    } else {
        LOCAL_CODES.with(|c| {
            let codes = c.0.read().unwrap();
            codes.get(addr).and_then(|(c, _)| c.get(&world).cloned())
        })
    };
    if let Some(code) = found {
        return code;
    }
    let code = kept_apart(
        lazy_code(d, known, scope).unwrap_or_else(|e| {
            interp::throw(format!(
                "decoding the IR of {}: {e}",
                name_of(name_id(decl_name_obj(d)))
            ))
        }),
        world,
    );
    if persistent {
        let mut codes = persistent_codes().write().unwrap();
        let worlds = codes.current().entry(addr).or_default();
        worlds.entry(world).or_insert(code).clone()
    } else {
        LOCAL_CODES.with(|c| {
            let mut c = c.0.write().unwrap();
            let local = c.current();
            if local.len() >= LOCAL_CODES_MAX {
                local.clear();
            }
            let (worlds, _) = local
                .entry(addr)
                .or_insert_with(|| (FxMap::default(), Shared::new(d.clone())));
            worlds.entry(world).or_insert(code).clone()
        })
    }
}

/// `code`, new, for the world `world`: marked as tried by the just-in-time compiler in [`ALONE`],
/// so that it is never compiled there.
fn kept_apart(mut code: Code, world: World) -> Arc<Code> {
    code.world = world;
    if world == ALONE {
        let _ = code.jit.set(None);
    }
    Arc::new(code)
}

/// spec 015 FR64: the pack at `path` (the deferred entries' own `Arc`, known by its address) as
/// its import read it (`id`), mapped once a process for the declarations decoded from it:
/// opening it again for each lookup (its file's identity read, its raw copy looked for), or
/// hashing its path, cost more than the `Decl` objects the decoding saves. `None` when the file
/// there now is another pack (written since the import).
fn decoded_pack(
    path: &Arc<std::path::Path>,
    id: PackKey,
) -> Option<Arc<slean_ir::packobj::PackSrc>> {
    type Packs = RwLock<FxMap<usize, (Arc<std::path::Path>, Arc<slean_ir::packobj::PackSrc>)>>;
    static PACKS: OnceLock<Packs> = OnceLock::new();
    let packs = PACKS.get_or_init(Default::default);
    let at = Arc::as_ptr(path) as *const u8 as usize;
    let known = packs.read().unwrap().get(&at).cloned();
    if let Some((p, src)) = known
        && Arc::ptr_eq(&p, path)
    {
        return (src.pack_key() == id).then_some(src);
    }
    let src = slean_ir::packobj::PackSrc::open(path).ok()?;
    if src.pack_key() != id {
        return None;
    }
    packs
        .write()
        .unwrap()
        .insert(at, (path.clone(), src.clone()));
    Some(src)
}

/// The key of a code decoded from a pack: its pack ([`slean_ir::packobj::PackSrc::key`]), its row
/// and the world of its module.
type PackCodeKey = (usize, u32, World);

/// spec 015 FR64: the codes decoded from imported declarations' pack rows, never dropped (as a
/// persistent `Decl` object is not). spec 015 FR73: a pack's key is its content's, the same for a
/// module built again after an edit of a module it imports only, so the world is part of it.
fn pack_codes() -> &'static RwLock<FxMap<PackCodeKey, Arc<Code>>> {
    static P: OnceLock<RwLock<FxMap<PackCodeKey, Arc<Code>>>> = OnceLock::new();
    P.get_or_init(Default::default)
}

/// spec 015 FR64: the code of the IR declaration `name` at value row `d` of the pack at `path`
/// (`id` at the import) in the world `world` of its module, whose bodies' names are `scope`'s,
/// decoded from the row; `None` when the pack there now is another, or the row holds another
/// declaration.
fn pack_code_at(
    path: &Arc<std::path::Path>,
    id: PackKey,
    d: u32,
    name: Name,
    world: World,
    scope: Scope,
) -> Option<Arc<Code>> {
    let src = decoded_pack(path, id)?;
    let key = (src.key(), d, world);
    let known = pack_codes().read().unwrap().get(&key).cloned();
    if known.is_some() {
        return known;
    }
    let code = slean_ir::packobj::pack_decl_code(&src, d, name.clone(), scope)
        .unwrap_or_else(|e| interp::throw(format!("decoding the IR of {name}: {e}")))?;
    Some(
        pack_codes()
            .write()
            .unwrap()
            .entry(key)
            .or_insert(kept_apart(code, world))
            .clone(),
    )
}

/// spec 015 FR60: the code of the declaration `f` with its body, as module `module`'s IR (its
/// `.ir`, read now) has it: a module file's import loads its imports' `.olean` alone, whose IR
/// entries are each declaration's signature (`exportIREntries`: a `def` is `.extern … [.opaque]`
/// there, whose native code stock's binary has for every `Init`, `Std` and `Lean` declaration and
/// slean's for some), decoded from its pack row when a pack holds the module (spec 015 FR64).
/// `None` when that IR holds no body of it (a C function's `@[extern]`) or cannot be read.
/// spec 015 FR73: in the world [`ALONE`], as the file is read now, not by the import. For a library
/// in no pack: [`LeanEnv::library_code`] finds it in one.
fn module_ir_body(module: FnId, f: FnId) -> Option<Arc<Code>> {
    use lean_types::ProdApi as _;
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_lean::env::pack_read::{built, find_deferred};
    static DECL_MAP_EXT: OnceLock<FnId> = OnceLock::new();
    let ext = DECL_MAP_EXT.get_or_init(|| intern(&Name::from_dotted("Lean.IR.declMapExt")));
    let parts = slean_lean::env::module_data::read_ir_parts_of_mod(name_obj(module)).ok()?;
    let decl_name = name_obj(f);
    // the `.ir` last (after the `.ir.sig`)
    let parts: Vec<_> = parts.iter().collect();
    parts.into_iter().rev().find_map(|p| {
        let entries = p
            .fst()
            .entries()
            .iter()
            .find(|e| name_id(e.fst().as_obj()) == *ext)?;
        let entries = lean_obj::LArray::<LObj>::from_obj(entries.snd().as_obj().clone());
        let code = match find_deferred(&entries, &decl_name) {
            Some(found) => {
                let d = found?;
                let (name, scope) = (name_of(f), Scope::Library);
                pack_code_at(&d.path, d.key, d.row, name, ALONE, scope)?
            }
            None => {
                let decls = lean_obj::LArray::<IrDecl>::from_obj(built(entries).into_obj());
                let d = slean_lean::compiler_ir::compiler::ir::compiler_m::find_at_sorted_q_ref(
                    &decls, &decl_name,
                )?;
                decl_code(d.as_obj(), Some(f), ALONE, Scope::Library)
            }
        };
        (!code.is_extern).then_some(code)
    })
}

/// How a [`LeanEnv`] holds its `Environment` and `Options` objects (spec 003 FR21): the holder
/// decides which threads may use the environment, and the compiler holds every use to it.
pub trait Objects {
    fn env(&self) -> &LeanEnvironment;
    fn opts(&self) -> &Options;
}

/// Borrowed from the call that made the environment (an entry point, a stub closure's
/// invocation), as the C++ interpreter refers to its caller's objects: holding references longer
/// would make them shared, and Lean's in-place updates of the environment copy shared objects
/// (allocations that count in heartbeats). Raw pointers: neither `Send` nor `Sync`.
pub struct Borrowed {
    env: RawLean,
    opts: RawLean,
}

impl Objects for Borrowed {
    fn env(&self) -> &LeanEnvironment {
        // SAFETY: a valid `Environment` for this value's life (`LeanEnv::new`'s contract).
        unsafe { lean_obj::ffi::borrow(&self.env) }
    }

    fn opts(&self) -> &Options {
        // SAFETY: valid `Options` for this value's life (`LeanEnv::new`'s contract).
        unsafe { lean_obj::ffi::borrow(&self.opts) }
    }
}

/// Held with the counts of the thread that made it, for that thread's interpreter kept past the
/// call ([`Env::owned`]): neither `Send` nor `Sync`.
pub struct Owned {
    env: LeanEnvironment,
    opts: Options,
}

impl Objects for Owned {
    fn env(&self) -> &LeanEnvironment {
        &self.env
    }

    fn opts(&self) -> &Options {
        &self.opts
    }
}

/// Held marked multi-threaded (atomic counts), for compiled code, which any thread runs, and for
/// a session's other threads ([`Env::shared`]): `Send` and `Sync`.
pub struct SharedObjs {
    env: Shared<LeanEnvironment>,
    opts: Shared<Options>,
}

impl Objects for SharedObjs {
    fn env(&self) -> &LeanEnvironment {
        self.env.get()
    }

    fn opts(&self) -> &Options {
        self.opts.get()
    }
}

/// An interpreter environment over a Lean `Environment` and `Options`, held as `O` says. Its
/// queries call Lean where `ir_interpreter.cpp` does (once per interpreter and function, ...),
/// except the lookup of an imported declaration's code, which the first environment of the same
/// imports answers for all of them ([`Found`], spec 015 FR36: a fresh interpreter per environment
/// otherwise looks up again every function it runs, 7.5% of Mathlib's Order/Basic); heartbeats
/// are a cheap heuristic (spec 001 FR5) and may charge fewer (FR2). slean-ir's own work (decoding
/// and compiling IR) is cached across interpreters.
///
/// spec 003 FR21: an environment over the objects of the thread that made it stays on that thread;
/// another thread gets its shared copy ([`Env::shared`], a [`SharedObjs`] one):
///
/// ```compile_fail,E0277
/// fn on_another_thread(env: slean_ir_capi::LeanEnv) {
///     std::thread::spawn(move || drop(env));
/// }
/// ```
pub struct LeanEnv<O: Objects = Borrowed> {
    objs: O,
    /// The last function whose module [`LeanEnv::imported_module`] found, and that module: a
    /// symbol lookup asks it twice in a row (`module_has_native_code`, then `native_names`),
    /// and the search costs a query of the imports' map (spec 015 FR34).
    module_memo: slean_base::sync::Mutex<Option<(FnId, Option<ImportedModule>)>>,
    /// What the modules it imports are, once asked for ([`LeanEnv::imports`]).
    imports: OnceLock<Arc<Imports>>,
}

/// spec 003 FR21's positive control, checked as this crate compiles: a shared environment crosses
/// threads.
const _: () = {
    const fn crosses_threads<T: Send + Sync>() {}
    crosses_threads::<LeanEnv<SharedObjs>>();
};

/// An imported module: its index among the imports and its name (no Lean object, so that a
/// shared environment's memo crosses threads).
#[derive(Clone)]
struct ImportedModule {
    idx: u64,
    name: FnId,
}

impl LeanEnv {
    /// Borrows `env` and `opts` for the call that creates this environment ([`Borrowed`]).
    ///
    /// # Safety
    /// `env` and `opts` are a valid Lean `Environment` and `Options` that outlive this value.
    pub unsafe fn new(env: Obj, opts: Obj) -> LeanEnv {
        LeanEnv::of(Borrowed {
            env: env as RawLean,
            opts: opts as RawLean,
        })
    }
}

impl<O: Objects> LeanEnv<O> {
    fn of(objs: O) -> LeanEnv<O> {
        LeanEnv {
            objs,
            module_memo: Default::default(),
            imports: Default::default(),
        }
    }

    /// The imported module that declares `f`, if any.
    fn imported_module(&self, f: &Name) -> Option<ImportedModule> {
        let id = intern(f);
        let mut memo = self.module_memo.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((g, m)) = &*memo
            && *g == id
        {
            return m.clone();
        }
        let env = self.env();
        let opt_idx = slean_lean::env::environment::get_module_idx_for_q(env, &name_obj(id));
        let found = opt_idx.get().and_then(|idx| {
            let i = idx.to_u64()?;
            let names = slean_lean::env::environment::all_imported_module_names(env);
            let name = names.get(i as usize)?;
            Some(ImportedModule {
                idx: i,
                name: name_id(name.as_obj()),
            })
        });
        *memo = Some((id, found.clone()));
        found
    }

    /// An imported module's name and its initializer's symbol.
    fn module_init_symbol(&self, m: &ImportedModule) -> (Name, String) {
        let pkg =
            slean_lean::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_by_idx_q(
                self.env(),
                &Nat::from_u64(m.idx),
            );
        let module_name = name_of(m.name);
        let init = slean_ir::name::module_init_fn_name(
            &module_name,
            pkg.get().map(|p| p.as_str()),
            slean_ir::name::IrPhases::All,
        );
        (module_name, init)
    }

    /// The imported module that declares `f`, in the world `world` where one is given. The boxed version of
    /// a function is in its module, whoever else declares a function of that name (spec 015 FR73).
    fn module_with(&self, f: &Name, world: Option<World>) -> Option<ImportedModule> {
        let its = |f: &Name| {
            let m = self.imported_module(f)?;
            let world_of = |m: &ImportedModule| self.imports().worlds[m.idx as usize];
            world.is_none_or(|w| world_of(&m) == w).then_some(m)
        };
        its(f).or_else(|| match f.last_str() {
            Some("_boxed") => its(&f.prefix()),
            _ => None,
        })
    }

    /// spec 003 FR25: the objects of this process that have the native code of the imported module `m`: those
    /// that define its initializer, but for one whose own module exports a function of its under that
    /// name.
    fn objects_of(&self, m: &ImportedModule) -> ModuleObjects {
        let now = slean_base::natives::initializers_generation();
        let (imports, at) = (self.imports(), m.idx as u32);
        let known = imports.objects.lock().unwrap().get(&at).cloned();
        if let Some((then, objects)) = known
            && then == now
        {
            return objects;
        }
        let init = self.module_init_symbol(m).1;
        let mut objects = abi::Object::with(&init);
        if !objects.iter().all(|o| o.is_program())
            && let Some(others) = self.exports().initializers.get(&init)
        {
            let init_of = |&idx: &u32| {
                let names = slean_lean::env::environment::all_imported_module_names(self.env());
                let name = name_id(names.get(idx as usize)?.as_obj());
                let idx = u64::from(idx);
                Some(self.module_init_symbol(&ImportedModule { idx, name }).1)
            };
            let others: Vec<String> = others.iter().filter_map(init_of).collect();
            objects.retain(|o| others.iter().all(|other| o.symbol(other).is_null()));
        }
        // (one whose initializer never ran has nothing to use: its functions read variables of its own, which
        // nothing computed)
        let first = objects.first().cloned().filter(|o| o.runs(&init));
        let objects = ModuleObjects {
            first: first.clone(),
            only: first.filter(|_| objects.len() == 1),
        };
        let mut all = imports.objects.lock().unwrap();
        all.insert(at, (now, objects.clone()));
        objects
    }

    /// spec 003 FR25: what the modules it imports export definitions under.
    fn exports(&self) -> &Exports {
        let imports = self.imports();
        imports.exports.get_or_init(|| {
            let mut exports = Exports::default();
            // (spec 015 FR77: what a library in memory exports is no symbol of this process)
            let names = slean_lean::env::environment::all_imported_module_names(self.env());
            let in_memory = |i: usize| {
                let library = imports.library.as_ref().zip(names.get(i));
                library.is_some_and(|(l, m)| l.has(&name_of(name_id(m.as_obj()))))
            };
            let users = |(i, scope): (usize, &Scope)| {
                (*scope != Scope::Library && !in_memory(i)).then_some(i)
            };
            for i in imports.scopes.iter().enumerate().filter_map(users) {
                let names = slean_lean::compiler_ir::compiler::export_attr::exported_by(
                    self.env(),
                    &Nat::from_u64(i as u64),
                );
                for name in names {
                    let name = name_of(name_id(name.as_obj()));
                    let name = name.last_str().unwrap_or_default();
                    if name.contains("initialize_") {
                        let of = exports.initializers.entry(name.to_string());
                        of.or_default().push(i as u32);
                    }
                    if abi::LIBM_NATIVES.contains(&name) {
                        exports.maths.get_or_insert_with(|| name.to_string());
                    } else if !exports.all.insert(name.to_string()) || name.starts_with("lp_") {
                        exports.shared.insert(name.to_string());
                    }
                    if exports.anyones.is_none() && abi::is_called_by_any(name) {
                        exports.anyones = Some(name.to_string());
                    }
                }
            }
            exports.log();
            exports
        })
    }

    /// spec 003 FR25: the names by which the code of one library calls what is not the function that a library
    /// this process was told of has under it: another file's, which came first, a C library's among them that
    /// only another library needs. `None` where a loaded library cannot be read again, as one deleted or
    /// replaced since: nothing says what it calls, so no library's code is used. (Beside libraries in memory
    /// that is an error: spec 015 FR77.)
    fn misbound(&self) -> Option<&slean_ir::code::FxSet<String>> {
        let imports = self.imports();
        imports
            .misbound
            .get_or_init(|| {
                let mut misbound = slean_ir::code::FxSet::default();
                let files = match imports.library {
                    Some(_) => Vec::new(),
                    None => abi::native_files(),
                };
                for file in &files {
                    let calls = match slean_ir::jit::shim::undefined_symbols(file) {
                        Ok(calls) => calls,
                        Err(e) => {
                            slean_base::logln!(
                                "native-names",
                                "{e}: nothing says what that library calls, so every function runs by its \
                                 definition"
                            );
                            return None;
                        }
                    };
                for c in calls {
                    if !c.starts_with("lp_") && !self.exports().all.contains(&c) {
                        continue;
                    }
                    let got = abi::lookup_symbol(&c);
                    let is_other = |other: &std::path::PathBuf| {
                        abi::Object::library(other, &c).is_some_and(|o| {
                            let its = o.symbol(&c);
                            !its.is_null() && its != got
                        })
                    };
                    if files.iter().any(is_other) {
                        slean_base::logln!(
                            "native-names",
                            "`{c}`: {} gets another file's function by that name; every function that calls one of \
                             it runs by its definition",
                            file.display()
                        );
                        misbound.insert(c);
                    }
                }
                }
                Some(misbound)
            })
            .as_ref()
    }

    /// spec 003 FR25: whether the code of the imported declaration `f`, or code that it calls, calls something by a
    /// name that is another's too ([`Exports::may_be_anothers`]), as far as the definitions here say: `true` where they
    /// do not, or where two modules declare one name. (Lean's library calls nothing by such a name; an `[init]`
    /// constant is only read.)
    fn calls_by_a_shared_name(&self, f: &Name) -> bool {
        use slean_ir::types::{Callable as _, Decl};
        let imports = self.imports();
        if imports.taken {
            return true;
        }
        let known = |g: FnId| imports.clear.lock().unwrap().contains(&g);
        let mut todo = Vec::from_iter((!known(intern(f))).then(|| f.clone()));
        let mut seen: slean_ir::code::FxSet<FnId> = todo.iter().map(intern).collect();
        while let Some(g) = todo.pop() {
            let module = self.imported_module(&g);
            let (Some(module), Some(d)) = (module, self.decoded(&g)) else {
                return true;
            };
            if imports.scopes[module.idx as usize] == Scope::Library || self.has_init_attr(&g) {
                continue;
            }
            let mut used = Vec::new();
            match &*d {
                Decl::Fdecl { body, .. } => body.callees(&mut used),
                // (C code of its own, or a function of a module read without its definitions)
                Decl::Extern { .. } if d.c_symbol().is_none() => return true,
                Decl::Extern { .. } => {}
            }
            for h in used {
                if self.why_missing(intern(&h)).is_some() {
                    return true;
                }
                // (`g._boxed` is the boxed version of `g`, which calls `g`, or a function of its own, which it is
                // too where `g` has no boxed version)
                let g = (h.last_str() == Some("_boxed")).then(|| h.prefix());
                let g = g.filter(|g| self.decoded(g).is_some());
                let own = match &g {
                    None => true,
                    Some(g) => self.find(intern(&h), false).is_some_and(|code| {
                        let g = self.find(intern(g), false);
                        g.is_none_or(|g| !code.is_boxed_version_of(&g))
                    }),
                };
                for h in g.into_iter().chain(own.then_some(h)) {
                    if !seen.insert(intern(&h)) {
                        continue;
                    }
                    if self.goes_by_a_shared_name(&h) {
                        return true;
                    }
                    if !known(intern(&h)) {
                        todo.push(h);
                    }
                }
            }
        }
        imports.clear.lock().unwrap().extend(seen);
        false
    }

    /// spec 003 FR25: whether the name in C of the declaration `f` or of its boxed version is another's too
    /// ([`Exports::may_be_anothers`]).
    fn goes_by_a_shared_name(&self, f: &Name) -> bool {
        use slean_ir::types::Callable as _;
        let stem = self.symbol_stem(f);
        let boxed = slean_ir::name::mangled_boxed_name(&stem);
        let c = self
            .decoded(f)
            .and_then(|d| d.c_symbol().map(str::to_string));
        let c = c.or_else(|| self.export_name(f)).unwrap_or(stem);
        let is_shared = |c: &String| {
            self.exports().may_be_anothers(c) || self.misbound().is_none_or(|m| m.contains(c))
        };
        [c, boxed].iter().any(is_shared)
    }

    /// The declaration of `f`, decoded.
    fn decoded(&self, f: &Name) -> Option<Arc<slean_ir::types::Decl>> {
        let f = intern(f);
        let code = self.find(f, false)?;
        if code.origin == slean_ir::code::PACK_ORIGIN || code.library != 0 {
            let m = self.module_of(f, &code).map(u64::from);
            return decoded_decl(self.find_decl_at(f, m)?.as_obj());
        }
        let p = code.origin as RawLean;
        // SAFETY: the `Decl` object that the code, held here, keeps alive.
        decoded_decl(unsafe { lean_obj::ffi::borrow::<LObj>(&p) })
    }

    /// This environment holding its own references, for this thread ([`Owned`]).
    fn owned_copy(&self) -> LeanEnv<Owned> {
        LeanEnv::of(Owned {
            env: self.env().clone(),
            opts: self.opts().clone(),
        })
    }

    /// This environment for any thread: its objects marked multi-threaded, as a value given to a
    /// task is ([`SharedObjs`]; spec 015 FR10).
    fn shared_copy(&self) -> LeanEnv<SharedObjs> {
        LeanEnv::of(SharedObjs {
            env: Shared::new(self.env().clone()),
            opts: Shared::new(self.opts().clone()),
        })
    }

    fn env(&self) -> &LeanEnvironment {
        self.objs.env()
    }

    fn opts(&self) -> &Options {
        self.objs.opts()
    }

    /// The IR declaration that Lean finds as `f` in the imported module `idx`, or the current module without one.
    fn find_decl_at(&self, f: FnId, idx: Option<u64>) -> Option<IrDecl> {
        slean_lean::compiler_ir::compiler::ir::compiler_m::find_interp_decl_at(
            self.env(),
            &name_obj(f),
            idx.map(Nat::from_u64).as_ref(),
        )
    }

    /// What the modules this environment imports are, kept with the answers for its header
    /// ([`FoundByImports`]).
    fn imports(&self) -> &Arc<Imports> {
        self.imports.get_or_init(|| {
            let header = self.env().base().private().header().as_obj();
            let known = FOUND_BY_IMPORTS.with(|c| {
                let c = c.0.read().unwrap();
                c.held(header.addr()).map(|(_, imports)| imports.clone())
            });
            known.unwrap_or_else(|| {
                let number = slean_lean::compiler_ir::compiler::init_attr::library_of(self.env());
                let library = slean_ir::library::numbered(number);
                let mut modules = self.seen_modules();
                for m in &mut modules {
                    let has = |l: &Arc<Library>| l.has(&name_of(m.name));
                    if library.as_ref().is_some_and(has) {
                        m.library = number;
                    }
                }
                let (lean, pack) = self.library_modules();
                // (spec 015 FR92: where two modules have a name, a body's names are those its
                // module saw, as a loaded library's are; an environment without one needs none)
                let taken = modules.iter().any(|m| !m.taken.is_empty());
                for (m, lean) in modules.iter_mut().zip(&lean) {
                    m.own_names = taken && !lean;
                }
                let scopes = modules
                    .iter()
                    .zip(lean)
                    .map(|(m, lean)| match (lean, m.own_names) {
                        (true, _) => Scope::Library,
                        (false, true) => Scope::Module(m.name),
                        (false, false) => Scope::Env,
                    });
                Arc::new(Imports {
                    worlds: slean_ir::code::worlds(&modules),
                    scopes: scopes.collect(),
                    pack,
                    taken,
                    places: OnceLock::new(),
                    listed: OnceLock::new(),
                    saw: Default::default(),
                    library,
                    objects: Default::default(),
                    exports: Default::default(),
                    misbound: Default::default(),
                    clear: Default::default(),
                })
            })
        })
    }

    /// spec 015 FR74: which of the modules this environment imports are Lean's own library's, and the
    /// pack the library was read from (its path and which it is).
    fn library_modules(&self) -> (Vec<bool>, Option<(Arc<std::path::Path>, PackKey)>) {
        use slean_lean::compiler_ir::compiler::{init_attr, ir::compiler_m};
        let (library, prelude) = init_attr::library_modules(self.env());
        let source = prelude.and_then(|i| {
            let ir = compiler_m::imported_ir_entries(self.env());
            slean_lean::env::pack_read::deferred_source(ir.get(i)?)
        });
        (library, source)
    }

    /// spec 015 FR73: the modules this environment imports, each in the version it reads
    /// ([`seen_versions`]).
    fn seen_modules(&self) -> Vec<SeenModule> {
        use lean_types::lean::environment::EnvironmentHeaderApi as _;
        let env = self.env();
        let header = slean_lean::env::environment::header(env);
        let names = slean_lean::env::environment::all_imported_module_names(env);
        let ir = slean_lean::compiler_ir::compiler::ir::compiler_m::imported_ir_entries(env);
        let read: Vec<_> = (0..names.len())
            .map(|i| header.module_data().get(i).zip(ir.get(i)))
            .collect();
        let shows = abi::shows_only_here();
        let mut modules: Vec<SeenModule> = names
            .iter()
            .zip(seen_versions(&read))
            .map(|(name, (version, imports))| SeenModule {
                name: name_id(name.as_obj()),
                version,
                imports,
                taken: Vec::new(),
                library: 0,
                shown: shows && slean_lean::env::module_data::is_a_tool_s(name),
                own_names: false,
            })
            .collect();
        for t in slean_lean::env::environment::names_taken(env).iter() {
            // (one of the module's names, by its place in the data or the IR this version of it is)
            let name = u64::from(t.ir) << 32 | u64::from(t.at);
            let by = t.by as usize;
            if by < modules.len()
                && let Some(m) = modules.get_mut(t.module as usize)
            {
                m.taken.push(slean_ir::code::Taken { name, by });
            }
        }
        modules
    }

    /// The index of the imported module `m`.
    fn place(&self, m: FnId) -> Option<u32> {
        let names = slean_lean::env::environment::all_imported_module_names;
        let places = self.imports().places.get_or_init(|| {
            let names = names(self.env());
            let ids = names.iter().map(|n| name_id(n.as_obj()));
            ids.zip(0..).collect()
        });
        places.get(&m).copied()
    }

    /// spec 015 FR92: what each imported module lists as its imports.
    fn listed(&self) -> &Vec<Listed> {
        use lean_types::lean::environment::{EnvironmentHeaderApi as _, ModuleDataApi as _};
        use lean_types::lean::setup::ImportApi as _;
        self.imports().listed.get_or_init(|| {
            let header = slean_lean::env::environment::header(self.env());
            let listed = |m: &lean_types::lean::environment::ModuleData| {
                let imports: Vec<_> = (m.imports().iter())
                    .filter_map(|i| {
                        Some(Listing {
                            module: self.place(name_id(i.module().as_obj()))?,
                            all: i.import_all(),
                            public: i.is_exported(),
                            meta: i.is_meta(),
                        })
                    })
                    .collect();
                Listed {
                    is_module: m.is_module(),
                    lacks: imports.len() != m.imports().len(),
                    imports,
                }
            };
            header.module_data().iter().map(listed).collect()
        })
    }

    /// spec 015 FR92: the modules the imported module `m` saw ([`modules_seen`]).
    fn saw(&self, m: u32) -> Arc<Saw> {
        if let Some(saw) = self.imports().saw.lock().unwrap().get(&m) {
            return saw.clone();
        }
        let listed = self.listed();
        let all: FxSet<u32> = modules_seen(listed, m, true).into_keys().collect();
        let library = |i: &u32| self.imports().scopes[*i as usize] == Scope::Library;
        let in_part = |i: &u32| !library(i) && self.data_of(*i) != Some(true);
        let saw = Arc::new(Saw {
            seen: modules_seen(listed, m, false),
            in_part: all.iter().copied().filter(in_part).collect(),
            lacks: std::iter::once(&m)
                .chain(&all)
                .any(|i| listed[*i as usize].lacks),
            all,
        });
        self.imports().saw.lock().unwrap().insert(m, saw.clone());
        saw
    }

    /// Whether the imported module `m` has an IR declaration named `f`.
    fn declares(&self, m: u32, f: &Name) -> bool {
        use slean_lean::compiler_ir::compiler::ir::compiler_m::interp_decl_row;
        let f = intern(f);
        match interp_decl_row(self.env(), &name_obj(f), &Nat::from_u64(m.into())) {
            Some(row) => row.is_some(),
            None => self.find_decl_at(f, Some(m.into())).is_some(),
        }
    }

    /// spec 015 FR92: whether this environment has all the data of the imported module `m`, or only what it
    /// shows the modules that import it; `None` for neither (its IR alone).
    fn data_of(&self, m: u32) -> Option<bool> {
        use lean_types::lean::environment::{EffectiveImportApi as _, EnvironmentHeaderApi as _};
        use lean_types::lean::setup::ImportApi as _;
        let header = slean_lean::env::environment::header(self.env());
        let import = header.modules().get(m as usize)?;
        let all = import.to_import().import_all() || !self.listed()[m as usize].is_module;
        import.has_data().then_some(all)
    }

    /// spec 015 FR92: whether the module `m` may show the modules that import it the name `f`: not when
    /// this environment has its public part alone, which lacks it.
    fn may_show(&self, m: u32, f: &Name) -> bool {
        use lean_types::lean::environment::{EnvironmentHeaderApi as _, ModuleDataApi as _};
        let header = slean_lean::env::environment::header(self.env());
        let data = header.module_data().get(m as usize);
        let Some(data) = data.filter(|_| self.data_of(m) == Some(false)) else {
            return true;
        };
        let f = name_obj(intern(f));
        let mut names = (data.const_names().iter()).chain(data.extra_const_names().iter());
        names.any(|n| n == &f)
    }

    /// spec 015 FR92: the module `m`, and what it imports, that have a declaration named `f`: the module
    /// `f` is found in here, those whose `f` that one took ([`slean_ir::code::Taken`]), and those whose
    /// names this environment has in part, by their IR.
    fn modules_with(&self, f: &Name, m: u32, saw: &Saw) -> Vec<u32> {
        let mut with = Vec::new();
        if let Some(here) = self.imported_module(f) {
            let here = here.idx as u32;
            with.push(here);
            if self.imports().taken {
                let taken = slean_lean::env::environment::names_taken(self.env());
                with.extend(taken.iter().filter(|t| t.by == here).map(|t| t.module));
                with[1..].sort_unstable();
                with.dedup();
                with.retain(|&i| i == here || self.declares(i, f));
            }
        }
        for &i in std::iter::once(&m).chain(&saw.in_part) {
            if !with.contains(&i) && self.declares(i, f) {
                with.push(i);
            }
        }
        with.retain(|i| *i == m || saw.all.contains(i));
        with
    }

    /// spec 015 FR92: `modules`, without the copies that a module made of a function it imports
    /// (`Lean.compileDecls`, with a `csimp` of its own perhaps): the function is the constant's
    /// module's, as in stock Lean, and a copy is no other function of the name. A helper of a module
    /// that never imported the constant's stays.
    fn without_copies(&self, mut modules: Vec<u32>, f: &Name) -> Vec<u32> {
        use lean_types::lean::environment::{EnvironmentHeaderApi as _, ModuleDataApi as _};
        let header = slean_lean::env::environment::header(self.env());
        let name = name_obj(intern(f));
        let has_constant = |i: &u32| {
            header
                .module_data()
                .get(*i as usize)
                .is_some_and(|d| d.const_names().iter().any(|n| n == &name))
        };
        let constants: Vec<u32> = modules.iter().copied().filter(has_constant).collect();
        if let [c] = constants[..] {
            modules.retain(|&i| i == c || !self.saw(i).all.contains(&c));
        }
        modules
    }

    /// spec 015 FR92: whose function the name `f` is in a body of the module `m`, which the environment imports: that of the module that has it, of `m` and what `m` imports. Of several, the one whose
    /// `f` the environment had that `m` was compiled in. `None` when none has the name, and when that
    /// environment had, or may have had, the `f` of several: a body does not say which of them it means (a
    /// constant that another module's helper has the name of, or that helper), so the call fails.
    fn owner(&self, m: u32, f: &Name) -> Option<Owner> {
        let saw = self.saw(m);
        if saw.lacks {
            return None;
        }
        let mut with = self.modules_with(f, m, &saw);
        let library = |i: &u32| self.imports().scopes[*i as usize] == Scope::Library;
        if !with.iter().any(library) && self.find(intern_in(Scope::Library, f), false).is_some() {
            if with.is_empty() {
                return Some(Owner::Library);
            }
            // (a package may have a function of the name of one in a module it does not import)
            let has = |i: &&u32| library(i) && self.declares(**i, f);
            with.extend(saw.all.iter().find(has));
        }
        if with.len() > 1 {
            with.retain(|&i| {
                i == m
                    || saw
                        .seen
                        .get(&i)
                        .is_some_and(|whole| *whole || self.may_show(i, f))
            });
        }
        let with = self.without_copies(with, f);
        let [one] = with[..] else {
            return None;
        };
        Some(match library(&one) {
            true => Owner::Library,
            false => Owner::Module(one),
        })
    }

    /// The name of the module being elaborated.
    fn here(&self) -> FnId {
        name_id(slean_lean::env::environment::main_module(self.env()).as_obj())
    }

    /// The name of the module `m`, or of the one being elaborated.
    fn module_name(&self, m: Option<u32>) -> Name {
        let names = slean_lean::env::environment::all_imported_module_names(self.env());
        let name = m.and_then(|m| names.get(m as usize));
        name.map_or_else(|| name_of(self.here()), |n| name_of(name_id(n.as_obj())))
    }

    /// The world of the module `m`, or of the one being elaborated, and whose functions the names in its bodies
    /// are.
    fn world_of(&self, m: Option<u32>) -> (World, Scope) {
        let imports = self.imports();
        m.map_or((HERE, Scope::Env), |m| {
            (imports.worlds[m as usize], imports.scopes[m as usize])
        })
    }

    /// The code of a declaration named `f` that the module `m`, or the one being elaborated, has, and whether it is
    /// the only one: the one that Lean finds first (spec 015 FR64: from its pack row where the module's IR is
    /// deferred in a pack, no Lean `Decl` object made; building one for each lookup was a third of
    /// `lean_eval_const`'s time on a cold file).
    fn first_named(&self, m: Option<u32>, f: FnId) -> (Option<Arc<Code>>, bool) {
        use slean_lean::compiler_ir::compiler::ir::compiler_m::{
            decls_named, interp_decl_row, may_be_declared_again,
        };
        let (world, scope) = self.world_of(m);
        let idx = m.map(|m| Nat::from_u64(m.into()));
        let name = name_of(f);
        let lean_name = name_obj(intern(&name));
        if let Some(idx) = &idx
            && let Some(Some(d)) = interp_decl_row(self.env(), &lean_name, idx)
        {
            let code = pack_code_at(&d.path, d.key, d.row, name, world, scope);
            return (code, d.alone);
        }
        let Some(d) = self.find_decl_at(f, m.map(u64::from)) else {
            return (None, true);
        };
        let alone = match &idx {
            Some(_) => decls_named(self.env(), &lean_name, idx.as_ref()).len() < 2,
            None => !may_be_declared_again(&lean_name),
        };
        (Some(decl_code(d.as_obj(), Some(f), world, scope)), alone)
    }

    /// spec 015 FR92: the code of the function that the module `m`, or the one being elaborated, declares as `f`; an
    /// error where it has two of that name whose code is not the same, as a call of it does not say which one it
    /// means. Lean's compiler makes names that a program may give a function of its own (`g._redArg` of a
    /// function `g`), and keeps both. The boxed version of a function `g` is none of the two: no body calls it by
    /// a name.
    fn declared(&self, m: Option<u32>, f: FnId) -> Result<Option<Arc<Code>>, String> {
        let (found, alone) = self.first_named(m, f);
        if alone {
            return Ok(found);
        }
        let name = name_of(f);
        // (a function that is compiled again can come out otherwise: Lean finds one of the two)
        if !name.is_like_the_compilers() || !self.is_a_programs(m, intern(&name)) {
            return Ok(found);
        }
        let all = self.all_named(m, intern(&name));
        let (world, scope) = self.world_of(m);
        let code = |d: &IrDecl| decl_code(d.as_obj(), Some(f), world, scope);
        let boxed = |d: &&IrDecl| self.is_boxed_version(m, f, &code(d));
        let mut its = all.iter().filter(|d| !boxed(d));
        let Some(first) = its.next() else {
            return Ok(found);
        };
        let written = |d: &IrDecl| decoded_decl(d.as_obj());
        if its.any(|d| written(d) != written(first)) {
            return Err(slean_ir::code::two_of(
                &name.display_cpp(),
                &self.module_name(m).display_cpp(),
            ));
        }
        Ok(Some(code(first)))
    }

    /// Every declaration that the module `m`, or the one being elaborated, has under the name `f`.
    fn all_named(&self, m: Option<u32>, f: FnId) -> Vec<IrDecl> {
        use slean_lean::compiler_ir::compiler::ir::compiler_m::decls_named;
        let idx = m.map(|m| Nat::from_u64(m.into()));
        decls_named(self.env(), &name_obj(f), idx.as_ref())
    }

    /// spec 015 FR92: whether a program declares a function under the name `f`, which the module `m`, or the one being
    /// elaborated, has. A function that is compiled again has several declarations, and those that the compiler
    /// names after it have as many. (A `module` file does not see every constant.)
    fn is_a_programs(&self, m: Option<u32>, f: FnId) -> bool {
        use lean_types::lean::environment::{
            KernelEnvironmentApi as _, LeanEnvironmentApi as _, VisibilityMapApi as _,
        };
        use slean_rt::containers::const_map::ConstMapExt as _;
        let constants = match m {
            Some(_) => self.env().base().private().constants_unrecorded(),
            None => self.env().checked().get().constants_unrecorded(),
        };
        let count = |f: FnId| self.all_named(m, f).len();
        constants.find_prime(&name_obj(f)).is_some()
            || (1..count(f)).contains(&count(intern(&name_of(f).prefix())))
    }

    /// spec 015 FR92: whether `code`, which the module `m`, or the one being elaborated, has as `f`, is the boxed
    /// version of a function `g` of it, `f` being `g._boxed`.
    fn is_boxed_version(&self, m: Option<u32>, f: FnId, code: &Code) -> bool {
        let name = name_of(f);
        let of = || self.declared(m, intern_beside(f, &name.prefix()));
        name.last_str() == Some("_boxed")
            && matches!(of(), Ok(Some(g)) if code.is_boxed_version_of(&g))
    }

    /// spec 015 FR92: the imported modules that declare a function as `f`, which `m` has first in this
    /// environment. The boxed version of a function `g` is none of them, and neither is a function of
    /// Lean's own library where a module outside it has one: the library's bodies name theirs in their
    /// own scope (FR74), so a name outside them is the other module's.
    fn functions_of(&self, m: u32, f: FnId) -> Vec<u32> {
        if !self.imports().taken {
            return vec![m];
        }
        let name = name_of(f);
        let taken = slean_lean::env::environment::names_taken(self.env());
        let others = taken.iter().filter(|t| t.by == m).map(|t| t.module);
        let mut modules: Vec<u32> = std::iter::once(m)
            .chain(others.filter(|&i| i != m && self.declares(i, &name)))
            .collect();
        modules[1..].sort_unstable();
        modules.dedup();
        let mut its: Vec<u32> = modules
            .into_iter()
            .filter(|&i| match self.declared(Some(i), f) {
                Ok(Some(code)) => !self.is_boxed_version(Some(i), f, &code),
                Ok(None) => false,
                Err(_) => true,
            })
            .collect();
        let library = |i: &u32| self.imports().scopes[*i as usize] == Scope::Library;
        if its.iter().any(|i| !library(i)) {
            its.retain(|i| !library(i));
        }
        self.without_copies(its, &name)
    }

    /// spec 015 FR92: why no function `f` that `m` has first can run, where several imported modules
    /// declare one: a body that names it does not say which of them it means, and the order of the
    /// imports is no answer. (A module that imports a constant named `Own.fs._lam_0` and the module
    /// whose helper that is calls the constant, whatever Lean finds first under the name.)
    fn two_imported(&self, m: u32, f: FnId) -> Option<String> {
        let its = self.functions_of(m, f);
        let [a, b, ..] = its[..] else {
            return None;
        };
        Some(format!(
            "cannot tell which function `{}` is: the modules `{}` and `{}` each have one of that name. {RENAME}",
            name_of(f).display_cpp(),
            self.module_name(Some(a)).display_cpp(),
            self.module_name(Some(b)).display_cpp()
        ))
    }

    /// spec 015 FR92: the module whose function `f` is, which `m` has first: another one that has it, where `m` has
    /// no more than the boxed version of a function `g`, or one of Lean's own library. `None` where several
    /// have one ([`LeanEnv::two_imported`]).
    fn whose_function(&self, m: u32, f: FnId) -> Option<u32> {
        match self.functions_of(m, f)[..] {
            [] => Some(m),
            [one] => Some(one),
            _ => None,
        }
    }

    /// spec 015 FR92: whether the function `f`, for which the imports have `imported`, is the one that the module
    /// being elaborated declares under the name, as `imported` is no more than the boxed version of a function
    /// `g`. An error where both are functions.
    fn is_declared_here(&self, f: FnId, imported: &Code) -> Result<bool, String> {
        let name = name_of(f);
        let of = self.imported_module(&name).map(|m| m.idx as u32);
        let Some(own) = self.declared(None, f)? else {
            return Ok(false);
        };
        if self.is_boxed_version(of, f, imported) {
            return Ok(true);
        }
        if self.is_boxed_version(None, f, &own) {
            return Ok(false);
        }
        Err(format!(
            "cannot tell which function `{}` is: the modules `{}` and `{}` each have one of that name. {RENAME}",
            name.display_cpp(),
            self.module_name(of).display_cpp(),
            self.module_name(None).display_cpp()
        ))
    }

    /// Where the function is that a body means by `f` ([`Env::code`]).
    fn whose(&self, f: FnId) -> Whose {
        let name = name_of(f);
        let here = || self.imported_module(&name).map(|m| m.idx as u32);
        match scoped(f) {
            None => match here() {
                None => Whose::Here,
                Some(m) => self
                    .whose_function(m, f)
                    .map_or(Whose::NoOnes, Whose::Module),
            },
            // spec 015 FR92: a name in an imported module's body is the one that module saw.
            Some((Scope::Module(m), _)) => match self.place(m) {
                None if m == self.here() => Whose::Here,
                m => match m.and_then(|m| self.owner(m, &name)) {
                    None => Whose::NoOnes,
                    Some(Owner::Library) => Whose::Library,
                    Some(Owner::Module(m)) => Whose::Module(m),
                },
            },
            // spec 015 FR74: a name Lean's library uses is the library's.
            Some(_) => {
                let library = |m: &u32| self.imports().scopes[*m as usize] == Scope::Library;
                here().filter(library).map_or(Whose::Library, Whose::Module)
            }
        }
    }

    /// Whose function this environment gives the name `f`; `None` for the current module's, or no
    /// one's.
    fn owner_here(&self, f: &Name) -> Option<Owner> {
        let m = self.imported_module(f)?;
        Some(match self.imports().scopes[m.idx as usize] {
            Scope::Library => Owner::Library,
            _ => Owner::Module(m.idx as u32),
        })
    }

    /// spec 015 FR77: the code of the function `f` (or of `f._boxed`) of the imported module `m`, when the
    /// run loaded the module: the library's, run there.
    fn loaded_code(&self, m: &ImportedModule, f: &Name, boxed: bool) -> Option<Option<Arc<Code>>> {
        let library = self.imports().library.as_ref()?;
        let m = name_of(m.name);
        library.has(&m).then(|| library.code(&m, f, boxed))
    }

    /// The code of the function `f` that the module `m`, or the one being elaborated, declares, or of its boxed
    /// version (spec 015 FR92). That one is what the module has as `f._boxed` where this is what the function's
    /// boxed version is; else slean makes it, a program having taken the name.
    fn code_in(&self, m: Option<u32>, f: FnId, boxed: bool) -> Option<Arc<Code>> {
        // (spec 015 FR77: a module the run loaded keeps its library's rule for its names)
        if let Some(m) = m
            && let Some(library) = self.imports().library.as_ref()
            && library.has(&self.module_name(Some(m)))
        {
            return library.code(&self.module_name(Some(m)), &name_of(f), boxed);
        }
        if !boxed {
            return self.declared(m, f).ok().flatten();
        }
        let name = intern_beside(f, &name_of(f).str("_boxed"));
        let (found, alone) = self.first_named(m, name);
        let found = found?;
        // (nobody declares anything in Lean's own library; and of an `extern` there is only what it takes)
        if alone && (found.scope == Scope::Library || found.is_extern) {
            return Some(found);
        }
        let g = self.declared(m, f).ok().flatten()?;
        match alone && found.is_boxed_version_of(&g) {
            true => Some(found),
            false => g.boxed(),
        }
    }

    /// The code of `f` (or of its boxed version): what the imports have, or a declaration of the module being
    /// elaborated.
    fn find(&self, f: FnId, boxed: bool) -> Option<Arc<Code>> {
        use slean_lean::compiler_ir::compiler::ir::compiler_m::may_be_declared_again;
        let found = self.found_in_imports(f, boxed);
        if let Found::Imported(code) = &found
            && (scoped(f).is_some() || !may_be_declared_again(&name_obj(f)))
        {
            return code.clone();
        }
        // (a boxed version that slean made)
        if let Some(g) = name_of(f).boxed_of() {
            return self.find(intern_beside(f, &g), true);
        }
        let Found::Imported(code) = found else {
            return self.code_in(None, f, boxed);
        };
        let Found::Imported(Some(function)) = self.found_in_imports(f, false) else {
            return code;
        };
        match self.is_declared_here(f, &function) {
            Ok(true) => self.code_in(None, f, boxed),
            Ok(false) => code,
            Err(_) => None,
        }
    }

    /// The code of `f` (or of its boxed version) in the modules that this environment imports, from what the first
    /// lookup in an environment of the same imports found ([`Found`], spec 015 FR36).
    fn found_in_imports(&self, f: FnId, boxed: bool) -> Found {
        let header = self.env().base().private().header().as_obj();
        let known = FOUND_BY_IMPORTS.with(|c| c.0.read().unwrap().get(header.addr(), f, boxed));
        if let Some(found) = known {
            return found;
        }
        let imports = self.imports();
        let name = name_of(f);
        if let Some(g) = name.boxed_of() {
            return self.found_in_imports(intern_beside(f, &g), true);
        }
        let found = match self.whose(f) {
            Whose::Here => Found::Local,
            Whose::Module(m) => Found::Imported(self.code_in(Some(m), f, boxed)),
            Whose::Library => {
                let library = intern_in(Scope::Library, &name);
                Found::Imported(match library == f {
                    true => self.library_code(&match boxed {
                        true => name.str("_boxed"),
                        false => name,
                    }),
                    false => self.find(library, boxed),
                })
            }
            Whose::NoOnes => Found::Imported(None),
        };
        FOUND_BY_IMPORTS.with(|c| {
            c.0.write().unwrap().insert(
                header.addr(),
                || (Shared::new(header.clone()), imports.clone()),
                f,
                boxed,
                found.clone(),
            )
        });
        found
    }

    /// spec 015 FR92: whether the symbols of the module `m`'s function `f` and of its boxed version are theirs in a
    /// library: not where the module declares a function under one of the names too.
    fn has_its_symbols(&self, m: u32, f: &Name) -> bool {
        let id = intern(f);
        let Ok(Some(code)) = self.declared(Some(m), id) else {
            return false;
        };
        let boxed = self.first_named(Some(m), intern(&f.str("_boxed")));
        let its = |w: Arc<Code>| w.is_extern || w.is_boxed_version_of(&code);
        let of = match f.last_str() {
            Some("_boxed") => self.code_in(Some(m), intern(&f.prefix()), true),
            _ => None,
        };
        boxed.1 && boxed.0.is_none_or(its) && of.is_none_or(|of| Arc::ptr_eq(&of, &code))
    }

    /// spec 015 FR92: the function that a program declares under the name `f`, `g._boxed`, besides the boxed
    /// version of `g`: `None` where one of the two is there alone, or none.
    fn beside_its_boxed(&self, f: FnId) -> Option<Arc<Code>> {
        let name = name_of(f);
        if name.last_str() != Some("_boxed") || name.boxed_of().is_some() {
            return None;
        }
        let boxed = self.find(intern_beside(f, &name.prefix()), true)?;
        let found = self.find(f, false);
        let other = found.filter(|other| !Arc::ptr_eq(other, &boxed))?;
        // (the boxed version of a function that is compiled again is another one each time)
        let its = self.is_a_programs(self.module_of(f, &other), intern(&name));
        its.then_some(other)
    }

    /// The imported module that has the function `f`, whose code is `code`: `None` for the one being elaborated,
    /// and for Lean's own library.
    fn module_of(&self, f: FnId, code: &Code) -> Option<u32> {
        match self.whose(f) {
            Whose::Module(m) if code.world != HERE => Some(m),
            _ => None,
        }
    }

    /// spec 015 FR92: whether a closure over `f`, `g._boxed`, is one over `g` in all the code that this environment
    /// runs, where a program declares the function `code` under the name too. It is where Lean's compiler knew the function that a program declares as one with a boxed version, so
    /// that a closure over that one is over `g._boxed._boxed`. The compiler takes the signature that it finds
    /// by the name, as this environment has it, or a module that sees both.
    fn is_closed_over_apart(&self, f: FnId, code: &Code) -> bool {
        use lean_types::lean::environment::{EnvironmentHeaderApi as _, ModuleDataApi as _};
        use lean_types::lean::setup::ImportApi as _;
        use slean_lean::compiler::lcnf::impure::explicit_boxing::has_a_boxed_version;
        if !has_a_boxed_version(self.env(), &name_obj(f)) {
            return false;
        }
        let g = intern_beside(f, &name_of(f).prefix());
        let g = (self.find(g, false)).and_then(|code| self.module_of(g, &code));
        let own = self.module_of(f, code);
        if g == own {
            return true;
        }
        let header = slean_lean::env::environment::header(self.env());
        let mut sees: Vec<(bool, bool)> = Vec::new();
        for (i, m) in (0..).zip(header.module_data().iter()) {
            let mut both = (g == Some(i), own == Some(i));
            for import in m.imports().iter() {
                let of = self.place(name_id(import.module().as_obj()));
                if let Some(of) = of.and_then(|i| sees.get(i as usize)) {
                    both = (both.0 || of.0, both.1 || of.1);
                }
            }
            if both == (true, true) {
                return false;
            }
            sees.push(both);
        }
        true
    }

    /// spec 015 FR74: the code of the function `f` of Lean's library as the toolchain's pack has it,
    /// body included: for one this environment has the signature of, or no trace (a helper no other
    /// module sees), or whose name it gives a user's function. `None` where the library is in no
    /// pack. spec 015 FR73: in the world [`ALONE`], as the pack is read now, not by the import.
    fn library_code(&self, f: &Name) -> Option<Arc<Code>> {
        let (path, id) = self.imports().pack.as_ref()?;
        let row = decoded_pack(path, *id)?.ir_row(f)?;
        pack_code_at(path, *id, row, f.clone(), ALONE, Scope::Library)
    }

    /// An `Option Name` query of `f`, decoded.
    fn name_query(
        &self,
        q: fn(LeanEnvironment, LName) -> lean_types::Option<LName>,
        f: &Name,
    ) -> Option<Name> {
        q(self.env().clone(), name_obj(intern(f)))
            .get()
            .map(|n| decode_name(n.as_obj()))
    }
}

type IrDecl = lean_types::lean::compiler::ir::basic::Decl;

impl<O: Objects> Env for LeanEnv<O> {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        self.find(f, false)
    }

    fn code_boxed(&self, f: FnId) -> Option<Arc<Code>> {
        self.find(f, true)
    }

    fn closed_over(&self, f: FnId) -> Result<FnId, String> {
        let Some(own) = self.beside_its_boxed(f) else {
            return Ok(f);
        };
        let (name, g) = (name_of(f), name_of(f).prefix());
        if self.is_closed_over_apart(f, &own) {
            return Ok(intern_beside(f, &g.boxed()));
        }
        Err(format!(
            "cannot tell which function `{}` is in a closure: the boxed version of `{}`, or the function that a \
             program declares under that name. {RENAME}",
            name.display_cpp(),
            g.display_cpp()
        ))
    }

    fn why_missing(&self, f: FnId) -> Option<String> {
        if !matches!(scoped(f), Some((Scope::Library, _)))
            && let Some(m) = self.imported_module(&name_of(f))
            && let Some(why) = self.two_imported(m.idx as u32, f)
        {
            return Some(why);
        }
        let imported = match self.whose(f) {
            Whose::Here => return self.declared(None, f).err(),
            Whose::Module(m) => self.declared(Some(m), f),
            Whose::Library => return None,
            // (the module saw several of the name, a boxed version among them perhaps)
            Whose::NoOnes => {
                let name = name_of(f);
                return self.imported_module(&name).map(|m| {
                    let its = self.functions_of(m.idx as u32, f);
                    let of = its.first().copied().unwrap_or(m.idx as u32);
                    format!(
                        "cannot tell which function `{}` is: the module `{}` has one of that name, and another                          module that the calling module imports has one too. {RENAME}",
                        name.display_cpp(),
                        self.module_name(Some(of)).display_cpp()
                    )
                });
            }
        };
        match imported {
            Ok(None) => None,
            Ok(Some(code)) => self.is_declared_here(f, &code).err(),
            Err(why) => Some(why),
        }
    }

    fn unclear(&self, f: FnId) -> bool {
        matches!(self.whose(f), Whose::NoOnes) && self.imported_module(&name_of(f)).is_some()
    }

    fn ir_body(&self, f: FnId) -> Option<Arc<Code>> {
        // spec 015 FR60: in the module that declares `f` (`g._boxed`'s is `g`'s, as
        // `findInterpDeclBoxed` looks it up)
        let name = name_of(f);
        let base = if name.last_str() == Some("_boxed") {
            name.prefix()
        } else {
            name
        };
        // Lean's binary has the library's functions, and no other module's: a package's needs a
        // library of its own (`precompileModules`), and is an error without one.
        let m = self
            .imported_module(&base)
            .filter(|_| self.gives(Scope::Library, &base))?;
        self.library_code(&name_of(f))
            .or_else(|| module_ir_body(m.name, f))
            .filter(|code| !code.is_extern)
    }

    fn symbol_stem(&self, f: &Name) -> String {
        slean_lean::compiler_ir::compiler::mod_pkg_ext::get_symbol_stem(
            self.env().clone(),
            name_obj(intern(f)),
        )
        .as_str()
        .to_string()
    }

    fn native_names(&self, f: &Name, boxed: bool) -> (String, Option<String>) {
        // `getSymbolStem` (`symbol_stem`), with the declaring module this lookup's
        // `module_has_native_code` found, mangling the decoded name: the stem is made as a Rust
        // string, and the boxed name only for a declaration that has a boxed version (spec 015
        // FR34).
        use slean_lean::compiler_ir::compiler::mod_pkg_ext;
        let pkg = match self.imported_module(f) {
            Some(m) => mod_pkg_ext::environment_get_module_package_by_idx_q(
                self.env(),
                &Nat::from_u64(m.idx),
            ),
            None => mod_pkg_ext::environment_get_module_package_q(self.env().clone()),
        };
        let stem = f.mangle(&slean_ir::name::package_symbol_prefix(
            pkg.get().map(|p| p.as_str()),
        ));
        let boxed = boxed.then(|| slean_ir::name::mangled_boxed_name(&stem));
        (stem, boxed)
    }

    fn export_name(&self, f: &Name) -> Option<String> {
        // `name::get_string`: the last string component.
        self.name_query(
            slean_lean::compiler_ir::compiler::export_attr::get_export_name_for_q,
            f,
        )
        .map(|n| n.last_str().unwrap_or_default().to_string())
    }

    fn gives(&self, scope: Scope, f: &Name) -> bool {
        let here = self.imported_module(f);
        match scope {
            Scope::Module(m) => here.is_some_and(|here| here.name == m),
            _ => here.map_or(Scope::Env, |m| self.imports().scopes[m.idx as usize]) == scope,
        }
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        self.name_query(
            slean_lean::compiler_ir::compiler::init_attr::get_init_fn_name_for_q,
            f,
        )
        .is_some()
    }

    fn module_has_native_code(&self, f: &Name) -> bool {
        // (the module being elaborated has none)
        let m = self.module_with(f, None);
        m.is_some_and(|m| self.objects_of(&m).first.is_some())
    }

    fn own_object(
        &self,
        f: &Name,
        world: Option<World>,
        kind: Kind,
    ) -> Option<Option<abi::Object>> {
        let module = self.module_with(f, world);
        // (Lean's own functions are slean's: spec 015 FR74)
        let library = |m: &ImportedModule| self.imports().scopes[m.idx as usize] == Scope::Library;
        if module.as_ref().is_some_and(library) {
            return None;
        }
        // (beside libraries in memory: what those use, spec 015 FR77)
        let beside = self.imports().library.as_ref().zip(module.as_ref());
        if let Some(object) = beside.and_then(|(l, m)| l.object(&name_of(m.name))) {
            return Some(object);
        }
        let place = module.as_ref().map(|m| m.idx as u32);
        let objects = module.map(|m| self.objects_of(&m)).unwrap_or_default();
        let object = match kind.is_constant() {
            true => objects.first,
            false => objects.only,
        };
        // An extern's wrapper, as Lean finds it: a file may declare one of the library's again.
        let wrapped = || {
            use slean_ir::types::Callable as _;
            let d = self.decoded(f);
            d.is_some_and(|d| d.ext().and_then(slean_ir::jit::c_extern_entry).is_some())
        };
        let is_signature = matches!(kind, Kind::Signature | Kind::Variable);
        if object.is_none() && is_signature && wrapped() {
            return None;
        }
        // What a library's code calls by a name is what the linkers found for it. Where that may be another
        // function than the one meant, the definition runs instead. An extern's C function and what an `[init]`
        // constant was set to have none here.
        let undefined = || match kind.is_constant() {
            true => self.has_init_attr(f),
            false => is_signature && wrapped(),
        };
        let its_own = |o: &abi::Object| {
            let clear = || {
                let Some(misbound) = self.misbound() else {
                    return false;
                };
                let exports = self.exports();
                let none =
                    exports.shared.is_empty() && exports.maths.is_none() && misbound.is_empty();
                exports.anyones.is_none() && (none || !self.calls_by_a_shared_name(f))
            };
            o.is_program() || clear() || undefined()
        };
        let its_names = |_: &abi::Object| place.is_none_or(|m| self.has_its_symbols(m, f));
        Some(object.filter(its_own).filter(its_names))
    }

    fn native_module(&self, f: &Name) -> Option<slean_ir::probe::NativeModule> {
        let module = self.imported_module(f)?;
        let (module, init_symbol) = self.module_init_symbol(&module);
        Some(slean_ir::probe::NativeModule {
            has_native: !abi::lookup_initializer(&init_symbol).is_null(),
            module,
            init_symbol,
        })
    }

    fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
        self.name_query(
            slean_lean::compiler_ir::compiler::init_attr::get_regular_init_fn_name_for_q,
            f,
        )
    }

    fn sorry_dep(&self, f: &Name) -> Option<Name> {
        self.name_query(
            slean_lean::compiler_ir::compiler::ir::compiler_m::get_sorry_dep,
            f,
        )
    }

    fn time_interpretation(&self, decl: Option<FnId>, f: &mut dyn FnMut()) {
        // `time_task t("interpretation", opts, fn)` in `with_interpreter`: nothing to time with the
        // profiler off.
        if !slean_lean::data::util::profile::get_profiler(self.opts().clone()) {
            return f();
        }
        /// The `Unit → α` closure `profileit` applies once: its fixed argument boxes the address
        /// of `f` below.
        unsafe extern "C-unwind" fn run(slot: Obj, _unit: Obj) -> Obj {
            // SAFETY: `slot` boxes the address of the `&mut dyn FnMut()` below, alive while
            // `lean_profileit` runs, which applies this closure once before it returns; both
            // arguments are scalars (nothing to release).
            let f = unsafe { &mut *(abi::lean_unbox(slot) as *mut &mut dyn FnMut()) };
            f();
            abi::lean_box(0)
        }
        let mut f: &mut dyn FnMut() = f;
        // SAFETY: a closure of arity 2 with one fixed scalar argument (the address of `f`, which
        // outlives the call: user-space addresses fit a box); `lean_profileit` borrows the fresh
        // category and this environment's options and takes the closure and `decl` owned; its
        // result is the closure's, a scalar.
        unsafe {
            let clo = abi::lean_alloc_closure(run as *const () as *mut std::ffi::c_void, 2, 1);
            abi::lean_closure_set(
                clo,
                0,
                abi::lean_box(&mut f as *mut &mut dyn FnMut() as usize),
            );
            let category = abi::mk_string("interpretation");
            let decl = match decl {
                Some(d) => into_raw(name_obj(d)) as Obj,
                None => abi::lean_box(0),
            };
            let r = abi::lean_profileit(category, raw(self.opts()), clo, decl);
            abi::lean_dec(r);
            abi::lean_dec(category);
        }
    }

    fn start_interpreter(&self) -> bool {
        // The interpreter's constructor: `opts.get_bool(interpreter.prefer_native, true)`.
        static PREFER: OnceLock<FnId> = OnceLock::new();
        let prefer = name_obj(
            *PREFER.get_or_init(|| intern(&Name::from_dotted("interpreter.prefer_native"))),
        );
        slean_lean::data::data::options::option_get_bool(self.opts().clone(), prefer, true)
    }

    fn closure_decl(&self, code: &Code) -> Obj {
        // spec 015 FR92: a boxed version that slean made has no declaration: the closure holds the function's own,
        // in an object that says so.
        if let Some(g) = code.name.boxed_of() {
            let g = self.find(intern_in(code.scope, &g), false);
            let Some(g) = g else {
                interp::throw(format!(
                    "(interpreter) unknown declaration '{}'",
                    code.name.display_cpp()
                ))
            };
            let p = self.closure_decl(&g) as RawLean;
            // SAFETY: the reference that this function gave.
            let of = unsafe { lean_obj::ffi::from_raw::<LObj>(p) };
            return into_raw(LObj::new_ctor(1, [of], 0).finish()) as Obj;
        }
        // spec 015 FR74: a function of Lean's library is that of its name in every environment: the
        // closure holds the name.
        match code.scope {
            Scope::Library => return into_raw(name_obj(intern(&code.name))) as Obj,
            // (spec 015 FR92: its module's name beside its own, as another may have the name)
            Scope::Module(m) => {
                let pair = [
                    name_obj(m).into_obj(),
                    name_obj(intern(&code.name)).into_obj(),
                ];
                return into_raw(LObj::new_ctor(0, pair, 0).finish()) as Obj;
            }
            Scope::Env => {}
        }
        // spec 015 FR64: a code decoded from its pack row has no `Decl` object. Its closure holds
        // the declaration's object, built from the pack as the lookup without FR64 builds it: a
        // closure outlives the process that made it (an import base written to disk and mapped by
        // the next `lean`), where a function's number names nothing or another function (it was
        // the number: tests/pkg/rebuild's worker indexed an empty table of names).
        if code.origin == slean_ir::code::PACK_ORIGIN {
            // (spec 015 FR73: `g._boxed` is in `g`'s module, or a function of that name in another one)
            let in_module_of = |f: &Name| {
                let m = self.imported_module(f)?;
                let its = self.imports().worlds[m.idx as usize] == code.world;
                its.then(|| self.find_decl_at(intern(&code.name), Some(m.idx)))?
            };
            let found = in_module_of(&code.name).or_else(|| match code.name.last_str() {
                Some("_boxed") => in_module_of(&code.name.prefix()),
                _ => None,
            });
            let Some(d) = found else {
                interp::throw(format!(
                    "(interpreter) unknown declaration '{}'",
                    code.name.display_cpp()
                ))
            };
            // the closure's reference
            return into_raw(d) as Obj;
        }
        // SAFETY: the code keeps its `Decl` object alive; the closure takes a new reference.
        unsafe { abi::lean_inc(code.origin as Obj) };
        code.origin as Obj
    }

    unsafe fn scoped_stub(&self, o: Obj) -> Option<FnId> {
        if abi::lean_is_scalar(o) {
            return None;
        }
        let p = o as RawLean;
        // SAFETY: an object `closure_decl` stored, alive while the closure is.
        let d = unsafe { lean_obj::ffi::borrow::<LObj>(&p) };
        // A name has a prefix and a last component, a `Decl` has four
        // fields or more.
        let c = d.ctor().filter(|c| c.num_objs() <= 2)?;
        if c.num_objs() == 1 {
            // SAFETY: as above: what a boxed version's closure holds.
            let g = unsafe { self.scoped_stub(raw(c.field(0)) as Obj) }?;
            return Some(intern_beside(g, &name_of(g).boxed()));
        }
        Some(match c.tag() {
            0 => intern_in(
                Scope::Module(name_id(c.field(0))),
                &name_of(name_id(c.field(1))),
            ),
            _ => intern_in(Scope::Library, &name_of(name_id(d))),
        })
    }

    unsafe fn stub_code(&self, o: Obj) -> Arc<Code> {
        if abi::lean_is_scalar(o) {
            return interp::numbered_stub_code(self, abi::lean_unbox(o) as FnId);
        }
        let p = o as RawLean;
        // SAFETY: an object `closure_decl` stored, alive while the closure is.
        let d = unsafe { lean_obj::ffi::borrow::<LObj>(&p) };
        // SAFETY: this function's argument.
        if let Some(f) = unsafe { self.scoped_stub(o) } {
            let code = self.code(f).or_else(|| interp::boxed_via_base(self, f));
            return match code {
                // spec 015 FR60: a signature runs its body
                Some(code) if code.is_extern => self.ir_body(f).unwrap_or(code),
                Some(code) => code,
                None => interp::throw_unknown(f),
            };
        }
        // spec 015 FR92: the boxed version that slean made of a function
        if let Some(c) = d.ctor().filter(|c| c.num_objs() == 1) {
            // SAFETY: as above.
            let g = unsafe { self.stub_code(raw(c.field(0)) as Obj) };
            return g.boxed().unwrap_or(g);
        }
        // spec 015 FR73: an imported declaration's code is its module's here, found as any call of
        // it finds it.
        let name = name_of(name_id(decl_name_obj(d)));
        // (a function that a program declares under such a name is no boxed version)
        let is_boxed = |g: &Name| {
            let g = self.find(intern(g), false);
            g.is_some_and(|g| decl_code(d, None, ALONE, Scope::Env).is_the_boxed_version_of(&g))
        };
        let (base, boxed) = match name.last_str() {
            Some("_boxed") if is_boxed(&name.prefix()) => (name.prefix(), true),
            _ => (name, false),
        };
        match self.imported_module(&base) {
            // (a library's holds names: above)
            Some(_) => self
                .find(intern(&base), boxed)
                .unwrap_or_else(|| decl_code(d, None, ALONE, Scope::Env)),
            None => decl_code(d, None, HERE, Scope::Env),
        }
    }

    fn main_returns_uint32(&self) -> bool {
        // Reading the `ConstantInfo` of `main` in the kernel environment.
        self.checked_constant(&name_obj(intern(&Name::from_dotted("main"))))
            .is_some_and(|ci| type_returns_uint32(LiveObj(raw(ci))).unwrap_or(false))
    }

    fn identity(&self) -> (usize, usize) {
        (raw(self.env()) as usize, raw(self.opts()) as usize)
    }

    fn imports(&self) -> usize {
        self.env().base().private().header().as_obj().addr()
    }

    fn closure_ctx(&self) -> (Obj, Obj) {
        // New references for the closure.
        (
            into_raw(self.env().clone()) as Obj,
            into_raw(self.opts().clone()) as Obj,
        )
    }

    fn jit_compile(&self, code: &Code, known: &slean_ir::interp::KnownCodes) {
        // The environment of the interpreter running `code`, which the compiled code's handle
        // keeps for every thread that runs the code: its counts must be atomic, or two threads
        // updating them at once lose updates and free it early.
        slean_ir::jit::compile_hot(Arc::new(self.shared_copy()), code, known);
    }

    fn extern_boxed(&self, code: &Code) -> Option<usize> {
        // The wrapper calls the extern's C function only: the copy is the compiler's.
        slean_ir::jit::compile_extern_boxed(Arc::new(self.shared_copy()), code)
    }

    fn stock_links(&self, f: &Name) -> bool {
        let Some(m) = self.imported_module(f) else {
            return false;
        };
        // (by the module's place: a package may have a `Std.Extra`)
        self.imports().scopes[m.idx as usize] == Scope::Library
    }

    fn owned(&self) -> Option<Arc<dyn Env>> {
        Some(Arc::new(self.owned_copy()))
    }

    fn shared(&self) -> Option<Arc<SharedEnv>> {
        Some(Arc::new(self.shared_copy()))
    }
}

impl<O: Objects> LeanEnv<O> {
    /// `env.checked.get.find? n`, which records no read: what a program computes does not depend on
    /// what its compiler reads of a constant's type.
    fn checked_constant(&self, n: &LName) -> Option<&lean_types::lean::declaration::ConstantInfo> {
        use slean_rt::containers::const_map::ConstMapExt as _;
        self.env()
            .checked()
            .get()
            .constants_unrecorded()
            .find_prime(n)
    }
}

/// spec 003 FR21: only an environment of multi-threaded objects compiles code, which any thread
/// runs and the JIT's threads keep.
impl LeanEnv<SharedObjs> {
    /// The IR declaration the compiler is given for `f`, if any.
    fn compilers_decl(&self, f: &Name) -> Option<Arc<slean_ir::types::Decl>> {
        // spec 015 FR10: the declarations of the module being elaborated are read from its
        // kernel-checked environment, which the running code may itself be producing (a
        // tactic's code, say): the compiler waits for none of them, leaving such a function to
        // the interpreter until that environment is ready.
        use slean_lean::compiler_ir::compiler::ir::compiler_m::may_be_declared_again;
        let ready =
            || lean_types::externs::init::system::io::get_task_state(&self.env().checked()) == 2;
        let listed = self.imported_module(f).is_some();
        if (!listed || may_be_declared_again(&name_obj(intern(f)))) && !ready() {
            return None;
        }
        // spec 015 FR73, FR74: the boxed version of a function is in its module. Another module's
        // declaration of that name is not compiled as it, nor it as the other's: a call of the name, and
        // a closure over it, are left to the interpreter, which tells them apart.
        if f.last_str() == Some("_boxed") {
            let g = f.prefix();
            let of = self.imported_module(&g);
            if of.is_none() && !ready()
                || !self.gives(Scope::Env, &g) && self.owner_here(&g) != self.owner_here(f)
                || self.beside_its_boxed(intern(f)).is_some()
            {
                return None;
            }
            if !listed && let Some(m) = of {
                let d = self.find_decl_at(intern(f), Some(m.idx));
                return d.and_then(|d| decoded_decl(d.as_obj()));
            }
        }
        self.decoded(f)
    }
}

impl slean_ir::jit::JitEnv for LeanEnv<SharedObjs> {
    fn body(&self, f: &Name) -> Option<Arc<slean_ir::types::Decl>> {
        // spec 015 FR77: a loaded library's function is compiled there, and called from here.
        let of = self.imported_module(f);
        match of.and_then(|m| self.loaded_code(&m, f, false)) {
            Some(_) => None,
            None => self.compilers_decl(f),
        }
    }

    fn signature(&self, f: &Name) -> Option<slean_ir::types::Signature> {
        self.compilers_decl(f).map(slean_ir::types::Signature::new)
    }

    fn id(&self, f: &Name) -> FnId {
        let module = self.imported_module(f);
        let scope = |m: ImportedModule| self.imports().scopes[m.idx as usize];
        intern_in(module.map_or(Scope::Env, scope), f)
    }

    fn compiles(&self, d: &slean_ir::types::Decl) -> bool {
        let slean_ir::types::Decl::Fdecl { name, body, .. } = d else {
            return true;
        };
        // spec 015 FR92: the interpreter finds out how the function takes its arguments
        if !slean_ir::boxed::called_as_boxed(d).is_empty() {
            return false;
        }
        let mut used = Vec::new();
        body.callees(&mut used);
        // (nor is a loaded library's: it is compiled in the library)
        let Some(m) = self.imported_module(name) else {
            return true;
        };
        match self.imports().scopes[m.idx as usize] {
            Scope::Library => used.iter().all(|f| self.gives(Scope::Library, f)),
            Scope::Module(_) => used.iter().all(|f| {
                let meant = self.owner(m.idx as u32, f);
                meant.is_some() && meant == self.owner_here(f)
            }),
            // spec 015 FR73: an imported function's code is that of every environment importing its
            // module in the same version, whatever the module being elaborated declares.
            _ => used.iter().all(|f| {
                self.imported_module(f).is_some()
                    || f.last_str() == Some("_boxed") && self.imported_module(&f.prefix()).is_some()
            }),
        }
    }
}

/// The IR declaration of a `Decl` object, decoded (cached for persistent, imported objects, until
/// their regions are released: [`ByAddr`]).
fn decoded_decl(d: &LObj) -> Option<Arc<slean_ir::types::Decl>> {
    static CACHE: OnceLock<RwLock<ByAddr<Arc<slean_ir::types::Decl>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    let persistent = is_persistent(d);
    if persistent && let Some(x) = cache.read().unwrap().get(d.addr()) {
        return Some(x.clone());
    }
    let decl = Arc::new(Decoder::new().decl(LiveObj(raw(d)), None).ok()?);
    if persistent {
        cache.write().unwrap().insert(d.addr(), decl.clone());
    }
    Some(decl)
}

fn make_lean_env(env: Obj, opts: Obj) -> Arc<dyn Env> {
    // SAFETY: objects of a stub closure's invocation or of a C entry point's arguments, which
    // outlive the interpreter using this environment.
    Arc::new(unsafe { LeanEnv::new(env, opts) })
}

fn init() {
    static INIT: OnceLock<()> = OnceLock::new();
    INIT.get_or_init(|| {
        abi::load_process().expect("the Lean runtime symbols of this process");
        interp::set_lean_env_factory(make_lean_env);
    });
}

/// spec 004 FR36: registers what slean-ir asks of these entry points, which live in this crate so
/// that slean-ir never depends on the Lean crate (slean-frontend calls this before any Lean code
/// runs, from `interpreter_entry_points`): the setup a stub closure over one of Lean's
/// environments runs first when no entry point did yet (spec 015 FR28), how many times regions
/// were released (spec 003 FR17, lean-containers'), and whether the executable's own symbol table,
/// or a native object's (spec 015 FR65), surely lacks a symbol (lean-obj's `dynsym`).
pub fn install() {
    interp::set_lean_env_factory_init(init);
    abi::set_own_symbols_lack(|name| {
        lean_obj::dynsym::has_table() && lean_obj::dynsym::lookup(name.as_bytes()).is_none()
    });
    abi::set_native_symbols_lack(|object, name| {
        lean_obj::dynsym::object_lacks(object, name.as_bytes()) == Some(true)
    });
    slean_ir::code::set_regions_generation(slean_rt::containers::regions::generation);
    // spec 010 FR24: an idle worker releases its cached interpreter and the environment it holds
    slean_rt::task::on_worker_idle(slean_ir::interp::release_thread_interpreter);
    // spec 043 FR20, spec 017 FR59: the code this process interprets and compiles tells of the fields of
    // the environment it reads itself: of all that matter once the process records what commands
    // read. Native code tells nothing: what an import left to be built is built before any runs.
    use slean_lean::env::raw_fields;
    watch_fields(&raw_fields::ALWAYS);
    raw_fields::set_watch_recording(|| watch_fields(&raw_fields::RECORDING));
    slean_base::natives::before_foreign_code(slean_lean::env::pack_read::build_all);
    // spec 044 FR19: a base's walk tells a stub closure's context from what its code receives
    slean_lean::env::session_base::set_stub_test(slean_ir::interp::is_stub_fn);
    // spec 015 FR86: a closure over code compiled just in time is saved as the interpreter's own
    slean_olean_abi::live::set_closure_hook(|o| {
        // SAFETY: a live closure the compactor writes; the stub made is a new reference.
        let stub = unsafe { interp::stub_of_compiled(o as Obj) };
        stub.map(|s| unsafe { lean_obj::ffi::from_raw::<LObj>(s as RawLean) })
    });
    // spec 003 FR27: `grind`'s goals, and a stub is code of Lean's to them
    lean_obj::states::set_stub_test(slean_ir::interp::is_stub_fn);
    slean_lean::grind::goal_fields::register_states();
}

/// Has slean-ir tell slean-lean's `raw_fields` of the reads of `fields`. Code compiled before that reads
/// such a field tells nothing: the process then counts as one with foreign code.
fn watch_fields(fields: &'static [slean_lean::env::raw_fields::Field]) {
    use slean_lean::env::raw_fields::{before_read, watched};
    let told = |o: Obj, i: u32| {
        let p = o as RawLean;
        // SAFETY: a live object, borrowed for the call (`field_reads`).
        before_read(unsafe { lean_obj::ffi::borrow::<LObj>(&p) }, i);
    };
    let reads: Vec<_> = watched(fields)
        .map(|(i, (objs, scalars))| (i, slean_ir::field_reads::header(objs, scalars)))
        .collect();
    if !slean_ir::field_reads::watch(&reads, told) {
        slean_base::natives::note_foreign_code();
    }
}

/// `with_interpreter` on a Lean environment: reuse this thread's interpreter if it runs on the
/// same environment and options.
fn with_lean_env<R>(env: Obj, opts: Obj, decl: FnId, f: impl FnOnce(&Interp) -> R) -> R {
    init();
    with_interpreter(make_lean_env(env, opts), Some(decl), f)
}

/// `Name.str .anonymous s` built as C++'s `name(char const *)` does: `ir_interpreter.cpp` builds
/// such names (for `main`), and what they allocate counts in heartbeats.
fn cpp_name(s: &str) -> LName {
    slean_init::core_data::init::prelude::name_mk_str(
        Value::from_obj(LObj::boxed(0)),
        LString::new(s),
    )
}

/// spec 044 FR27: records the environment `env` with the options `opts` (both borrowed) as the bound
/// session's for compiled code's calls back into the interpreter
/// (`interp::note_bound_session_env`): a session's import, which taking an import base makes
/// without entering the interpreter (spec 044 FR17). Returns `()`.
///
/// # Safety
/// Called with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_ir_note_session_env(env: Obj, opts: Obj) -> Obj {
    init();
    interp::note_bound_session_env(&make_lean_env(env, opts));
    abi::lean_box(0)
}

/// `evalConstCore (Î±) (env : @& Environment) (opts : @& Options) (constName : @& Name) :
/// Except String Î±`.
///
/// # Safety
/// Called by Lean's compiled code with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_eval_const(env: Obj, opts: Obj, c: Obj) -> Obj {
    // SAFETY: valid borrowed arguments (Lean's C++ entry point's signature); the result is an
    // owned `Except String Î±` holding the value `run_boxed` returned.
    unsafe {
        let cp = c as RawLean;
        let c = lean_obj::ffi::borrow::<LObj>(&cp);
        let r = catch(|| Ok(name_id(c)))
            .and_then(|f| with_lean_env(env, opts, f, |i| i.catch(|| run_boxed(i, f, &mut []))));
        match r {
            Ok(v) => {
                let o = abi::lean_alloc_ctor(1, 1, 0);
                abi::lean_ctor_set(o, 0, v);
                o
            }
            Err(msg) => {
                let o = abi::lean_alloc_ctor(0, 1, 0);
                abi::lean_ctor_set(o, 0, abi::mk_string(&msg));
                o
            }
        }
    }
}

/// `interpreter::run_main`, with `main`'s arguments as Lean's `List String` (borrowed).
///
/// # Safety
/// `args` is a valid `List String`.
unsafe fn run_main(i: &Interp, args: Obj) -> interp::IResult<u32> {
    let f = intern(&Name::from_dotted("main"));
    // `get_decl("main")`
    let n = cpp_name("main");
    let code = i.env().code(f);
    drop(n);
    let Some(code) = code else {
        return Err(interp::fail("(interpreter) unknown declaration 'main'"));
    };
    // SAFETY: Lean objects as `run_main` builds and passes them; `w` is the owned IO result.
    unsafe {
        let mut call_args = Vec::new();
        if code.params.len() == 2 {
            // `List String â IO _`
            abi::lean_inc(args);
            call_args.push(args);
        }
        call_args.push(abi::lean_io_mk_world());
        // `call_boxed("main", ...)`
        let n = cpp_name("main");
        let w = i.call_boxed(f, &mut call_args)?;
        drop(n);
        Ok(if abi::lean_io_result_is_ok(w) {
            // `m_env.get("main").get_type()`
            let n = cpp_name("main");
            let ret = if i.env().main_returns_uint32() {
                abi::lean_unbox_uint32(abi::lean_io_result_get_value(w))
            } else {
                0
            };
            drop(n);
            abi::lean_dec_ref(w);
            ret
        } else {
            abi::lean_io_result_show_error(w);
            abi::lean_dec_ref(w);
            1
        })
    }
}

/// `runMain (env : @& Environment) (opts : @& Options) (args : @& List String) : BaseIO UInt32`.
///
/// An error escapes Lean's `runMain` in C++ and ends the process after printing it; here it is
/// printed the same way and `runMain` returns 1.
///
/// # Safety
/// Called by Lean's compiled code with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_eval_main(env: Obj, opts: Obj, args: Obj) -> u32 {
    // SAFETY: valid borrowed arguments (Lean's C++ entry point's signature).
    unsafe {
        init();
        // `run_main(env, opts, args)` passes `name("main")` to `with_interpreter`.
        let n = cpp_name("main");
        let main = intern(&Name::from_dotted("main"));
        let r = with_lean_env(env, opts, main, |i| i.catch(|| run_main(i, args)));
        drop(n);
        match r {
            Ok(code) => code,
            Err(msg) => {
                abi::print_error(&msg);
                1
            }
        }
    }
}

/// `runInit (env : @& Environment) (opts : @& Options) (decl initDecl : @& Name) : IO Unit`, whose C
/// entry point took a trailing unused world argument until v4.37 (spec 036 FR3): the function is
/// written once, with or without it.
macro_rules! lean_run_init {
    ($($world:ident: $world_ty:ty)?) => {
        /// `runInit (env : @& Environment) (opts : @& Options) (decl initDecl : @& Name) : IO Unit`.
        ///
        /// # Safety
        /// Called by Lean's compiled code with valid borrowed objects.
        #[unsafe(no_mangle)]
        pub unsafe extern "C-unwind" fn lean_run_init(
            env: Obj,
            opts: Obj,
            decl: Obj,
            init_decl: Obj,
            $($world: $world_ty,)?
        ) -> Obj {
            // SAFETY: valid borrowed arguments (Lean's C++ entry point's signature); the result is
            // an owned IO result.
            unsafe {
                let (dp, ip) = (decl as RawLean, init_decl as RawLean);
                let (d, i) = (
                    lean_obj::ffi::borrow::<LObj>(&dp),
                    lean_obj::ffi::borrow::<LObj>(&ip),
                );
                match catch(|| Ok((name_id(d), name_id(i)))) {
                    Ok((decl, init_decl)) => {
                        with_lean_env(env, opts, decl, |i| interp::run_init(i, decl, init_decl))
                    }
                    Err(msg) => abi::lean_io_result_mk_error(abi::lean_mk_io_user_error(
                        abi::mk_string(&msg),
                    )),
                }
            }
        }
    };
}

lean_run_init!(_world: Obj);

/// The IO result of loading a library or initializing a module of it, `Ok` with the boxed `value`.
fn loaded(r: Result<Obj, slean_ir::library::Failed>) -> Obj {
    use slean_ir::library::Failed;
    // SAFETY: owned objects.
    unsafe {
        match r {
            Ok(value) => abi::lean_io_result_mk_ok(value),
            Err(Failed::Io(e)) => abi::lean_io_result_mk_error(e),
            Err(Failed::Message(m)) => {
                abi::lean_io_result_mk_error(abi::lean_mk_io_user_error(abi::mk_string(&m)))
            }
        }
    }
}

/// spec 015 FR77: loads the libraries that Lake's files `lists` say (`Array String`), in this order;
/// `dirs`: the directories of the search path (`Array String`). Runs the initializers of the plugins
/// of the list of index `plugin`, if there is one, for the bound session ([`Library::load`]). The
/// number of the library they make (`Nat`).
///
/// # Safety
/// Called with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_library_load(lists: Obj, dirs: Obj, plugin: u32) -> Obj {
    init();
    let paths = |o: Obj| -> Vec<std::path::PathBuf> {
        let o = o as RawLean;
        // SAFETY: a valid borrowed array of strings (the caller's contract).
        let paths = unsafe { lean_obj::ffi::borrow::<LArray<LString>>(&o) };
        paths.iter().map(|p| p.as_str().into()).collect()
    };
    let library = Library::open(&paths(lists), &paths(dirs));
    loaded(library.map_err(Into::into).and_then(|l| {
        l.load(plugin as usize)?;
        Ok(abi::lean_box(l.number as usize))
    }))
}

/// spec 015 FR77: runs the initializer of the module `module` (`Name`) of the library `library` for
/// `phase` (0 the runtime's, 1 the `meta` one's, 2 both), if it did not run yet: whether the library
/// has the module (`Bool`).
///
/// # Safety
/// Called with a valid borrowed object.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_library_init(library: u32, module: Obj, phase: u8) -> Obj {
    use slean_ir::name::IrPhases;
    let module = module as RawLean;
    // SAFETY: a valid borrowed `Name` (the caller's contract).
    let module = name_of(name_id(unsafe { lean_obj::ffi::borrow::<LObj>(&module) }));
    let phase = match phase {
        0 => IrPhases::Runtime,
        1 => IrPhases::Comptime,
        _ => IrPhases::All,
    };
    let ran = match slean_ir::library::numbered(library) {
        Some(l) => l.run_mod_init(&module, phase),
        None => Ok(false),
    };
    loaded(ran.map(|ran| abi::lean_box(ran.into())))
}

/// spec 015 FR77: whether `module` (`Name`) is one of the library `library`.
///
/// # Safety
/// Called with a valid borrowed object.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_library_has(library: u32, module: Obj) -> u8 {
    let module = module as RawLean;
    // SAFETY: a valid borrowed `Name` (the caller's contract).
    let module = name_of(name_id(unsafe { lean_obj::ffi::borrow::<LObj>(&module) }));
    slean_ir::library::numbered(library)
        .is_some_and(|l| l.has(&module))
        .into()
}

/// `runModInitCore (sym : @& String) : IO Bool`: runs the native initializer `sym` if this
/// process has it.
///
/// # Safety
/// Called by Lean's compiled code with a valid borrowed string.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_run_mod_init_core(sym: Obj) -> Obj {
    // SAFETY: a valid borrowed string (Lean's C++ entry point's signature); the symbol is a
    // module initializer `lean_object *(uint8_t)` returning an owned IO result.
    unsafe {
        init();
        let sp = sym as RawLean;
        let name = lean_obj::ffi::borrow::<LString>(&sp).as_str().to_string();
        let p = abi::lookup_initializer(&name);
        // (a module without one runs `runInitAttrForMod`'s interpreted path)
        if p.is_null() {
            return abi::lean_io_result_mk_ok(abi::lean_box(0));
        }
        let f =
            std::mem::transmute::<*mut std::ffi::c_void, unsafe extern "C-unwind" fn(u8) -> Obj>(p);
        let r = f(0);
        if abi::lean_io_result_is_ok(r) {
            abi::lean_dec(r);
            abi::lean_io_result_mk_ok(abi::lean_box(1))
        } else {
            r
        }
    }
}

/// The addresses of the C entry points, for binaries that link Lean's C code statically: a
/// reference from code the binary uses makes the linker keep them (they replace the C++
/// definitions, which the link renames out of the way).
pub fn entry_points() -> [*const (); 10] {
    [
        lean_eval_const as *const (),
        lean_eval_main as *const (),
        lean_run_init as *const (),
        lean_run_mod_init_core as *const (),
        slean_library_load as *const (),
        slean_library_init as *const (),
        slean_library_has as *const (),
        // Called by object code only.
        slean_ir::interp::slean_ir_throw as *const (),
        slean_ir::interp::slean_ir_rt_stack_escape as *const (),
        slean_ir::interp::slean_ir_add_heartbeats as *const (),
    ]
}

#[cfg(test)]
mod seen_versions_tests {
    use super::*;
    use lean_types::lean::environment::ModuleData;
    use slean_base::sync::{Mutex, mpsc};
    use slean_lean::env::pack_read::read_package;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::Duration;

    /// The core modules in `lib`'s directory `Init/Data/Nat`, each from its own `.olean` and `.ir`, in one
    /// pack in `dir`; their names.
    fn pack(lib: &std::path::Path, dir: &std::path::Path) -> Vec<String> {
        use slean_olean::image::Image;
        let mut names: Vec<String> = std::fs::read_dir(lib.join("Init/Data/Nat"))
            .expect("the core's modules")
            .filter_map(|e| Some(e.ok()?.file_name().to_str()?.strip_suffix(".olean")?.into()))
            .map(|m: String| format!("Init.Data.Nat.{m}"))
            .collect();
        names.sort();
        let packs: Vec<_> = names
            .iter()
            .map(|m| {
                let olean = lib.join(m.replace('.', "/")).with_extension("olean");
                let img = Image::open_module(&olean).expect("a module");
                let ir = [olean.with_extension("ir.sig"), olean.with_extension("ir")];
                let ir = Image::open_chain(&ir).expect("its IR");
                let p = slean_pack::adapter::module_pack(m, &img, Some(&ir), Vec::new());
                slean_pack::raw::Pack::open(Arc::new(p.expect("its pack"))).expect("a pack")
            })
            .collect();
        let raw = slean_pack::merge::package(&packs.iter().collect::<Vec<_>>()).expect("one pack");
        std::fs::write(dir.join(slean_pack::install::CORE), raw).expect("written");
        names
    }

    /// spec 015 FR73: threads that ask for the versions of the modules read so far, beside a thread
    /// that reads more of them from a pack, all finish: asking reads three tables, two of which the
    /// reading adds to, and adds to the third.
    #[test]
    fn versions_are_asked_for_beside_an_import() {
        let Some(stock) = slean_test_env::stock_lean() else {
            return;
        };
        let lib = stock.join("lib/lean");
        let dir = std::env::temp_dir().join(format!("slean-seen-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let names = pack(&lib, &dir);
        assert!(names.len() > 10, "{names:?}");
        type Read = (Shared<ModuleData>, Shared<lean_obj::LArray<LObj>>);
        let read: Arc<Mutex<Vec<Read>>> = Arc::default();
        let reading = Arc::new(AtomicBool::new(true));
        let (done, finished) = mpsc::channel();
        for _ in 0..8 {
            let (read, reading, done) = (read.clone(), reading.clone(), done.clone());
            std::thread::spawn(move || {
                let mut last = false;
                while !last {
                    last = !reading.load(Ordering::Acquire);
                    let read = read.lock().unwrap().clone();
                    let modules: Vec<_> =
                        read.iter().map(|(d, i)| Some((d.get(), i.get()))).collect();
                    let seen = seen_versions(&modules);
                    assert!(seen.iter().all(|(version, _)| version.is_some()));
                }
                done.send(read.lock().unwrap().len()).unwrap();
            });
        }
        let n = names.len();
        std::thread::spawn(move || {
            let name = |m: &str| {
                m.split('.')
                    .fold(LName::anonymous(), |p, c| LName::str(p, LString::new(c)))
            };
            let ext = name("Lean.IR.declMapExt");
            for m in names {
                let name = name(&m);
                let parts = |ir| {
                    read_package(&dir, &name, ir, 3)
                        .expect("held")
                        .expect("read")
                };
                let (data, ir) = (parts(false), parts(true));
                let data = data.iter().last().expect("its private part").fst().clone();
                let ir = ir.iter().last().expect("its IR").fst().entries().clone();
                let decls = ir.iter().find(|e| *e.fst() == ext);
                let decls = decls.expect("its IR declarations").snd().clone();
                read.lock()
                    .unwrap()
                    .push((Shared::new(data), Shared::new(decls)));
            }
            reading.store(false, Ordering::Release);
            let _ = std::fs::remove_dir_all(&dir);
            done.send(n).unwrap();
        });
        for _ in 0..9 {
            let read = finished.recv_timeout(Duration::from_secs(60));
            assert_eq!(read, Ok(n), "a thread waits for another that waits for it");
        }
    }
}

#[cfg(test)]
mod version_abi_tests {
    use super::*;

    #[test]
    fn run_init_entry_point_signature() {
        let _: unsafe extern "C-unwind" fn(Obj, Obj, Obj, Obj, Obj) -> Obj = lean_run_init;
    }
}
