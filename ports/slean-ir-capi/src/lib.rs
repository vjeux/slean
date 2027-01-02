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
mod ahead;
pub mod dynlib;
mod literal;
mod runtime;

use slean_base::code_exts::CodeExt;
use slean_base::shares::Shares;
use slean_base::sync::{Arc, OnceLock, RwLock};
use slean_rt::containers::asked;

// spec 004 FR54: the unit tests link Lean's CaDiCaL bindings, which slean-lean calls.
#[cfg(test)]
use slean_cadical as _;
#[cfg(test)]
use slean_lean_capi as _;

use lean_obj::ffi::{as_raw, into_raw};
use lean_obj::{LArray, LString, Nat, Obj as LObj, Shared, Value};
use lean_types::init::prelude::Name as LName;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;

use lean_types::prelude::*;
use slean_base::names::Part;
use slean_ir::abi::{self, Obj};
use slean_ir::code::{
    ALONE, ByAddr, ByImports, Code, FnId, FxMap, HERE, Listed, Meaning, ReadFrom, SeenModule,
    World, intern, name_of,
};
use slean_ir::decode::{Decoder, LiveObj};
use slean_ir::fileenv::OnDisk;
use slean_ir::initialized;
use slean_ir::interp::{
    self, Env, Interp, SharedEnv, catch, run_boxed, type_returns_uint32, with_interpreter,
};
use slean_ir::library::Library;
use slean_ir::meant::{self, Had, Meant, Modules, Named, meant};
use slean_ir::name::{Name, Owner};
use slean_ir::native::Kind;
use slean_lean::compiler_ir::compiler::init_attr::Whose;
use slean_lean::compiler_ir::compiler::ir::compiler_m::Which;
use slean_lean::compiler_ir::compiler::two_of_a_name;
use slean_pack::raw::Key as PackKey;
use slean_tables::parsers;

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
    static C: slean_ir::code::FnSlots<lean_obj::PersistentCell<LName>> =
        slean_ir::code::FnSlots::new();
    let known = |g: FnId| C.get(g).and_then(|s| s.get()).map(|p| p.to_owned());
    if let Some(n) = known(f) {
        return n;
    }
    if !slean_base::mem::is_for_the_process() {
        return slean_base::mem::for_the_process(|| name_obj(f));
    }
    let name = name_of(f);
    if name.owner().is_some() {
        return name_obj(intern(&name.plain()));
    }
    let prefix = name.prefix();
    let parent = (!prefix.is_anonymous()).then(|| slean_ir::code::interned(&prefix));
    let n = match parent.flatten().and_then(known) {
        Some(p) => lean_name_from(p, name.last().into_iter(), name.lean_hash()),
        None => lean_name_from(
            Value::from_obj(LObj::boxed(0)),
            name.parts(),
            name.lean_hash(),
        ),
    };
    // A scalar (the anonymous name) is persistent too.
    match lean_obj::Persistent::of(&n) {
        Some(p) => C.slot(f).set(p).to_owned(),
        None => n,
    }
}

/// A new persistent Lean `Name`: `base` (persistent, or anonymous) with these parts more, as an object that holds `hash`. Lean's C++
/// interpreter passes the IR's own name objects to the environment queries, so building these is
/// not counted in heartbeats.
fn lean_name_from<'a>(base: LName, parts: impl Iterator<Item = Part<'a>>, hash: u64) -> LName {
    abi::without_heartbeats(|| {
        let of_parts = parts.fold(base, lean_types::names::with);
        let o = lean_types::names::holding(of_parts, hash);
        if !o.as_obj().is_scalar() {
            // SAFETY: an object this function owns, made immortal.
            unsafe { abi::lean_mark_persistent(raw(&o)) };
        }
        o
    })
}

/// The Lean `Name` object of the function's name `f` for one question, which it goes with. ([`name_obj`]'s is there for good, as the name's id is.) It isn't counted in
/// heartbeats either.
fn name_obj_for_now(f: &Name) -> LName {
    abi::without_heartbeats(|| lean_types::names::object(f))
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

/// spec 015 FR36: what an imported module has for the names of functions, for all files that have the same of it ([`HasOf`]).
#[derive(Default)]
struct ModuleCodes {
    /// spec 015 FR92: whether it has a name twice, once asked for ([`LeanEnv::names_one_twice`]).
    twice: OnceLock<bool>,
    /// The code found for a function, or for its boxed version: none where the module has none, or two.
    codes: RwLock<FxMap<(FnId, bool), Option<Arc<Code>>>>,
    /// spec 012 FR8: its constants that describe a parser, as far as somebody has asked for one.
    parsers: RwLock<FxMap<FnId, Arc<ParserOf>>>,
}

/// spec 012 FR8: a constant that describes a parser, for all files that have the same of its module.
#[derive(Default)]
struct ParserOf {
    /// What the module's code names of others as the constant is computed ([`slean_ir::fixed::others_named`]).
    others: OnceLock<Option<Vec<FnId>>>,
    /// Whether evaluating it gives the same to every file in which each of these is Lean's own function ([`slean_ir::fixed::is_everyones`]): such a one asked.
    is_everyones: OnceLock<bool>,
    /// Who works out one of these two ([`ParserOf::known`]).
    at_it: slean_base::sync::Mutex<()>,
    place: Arc<parsers::Place>,
}

impl ParserOf {
    /// What `its` says, one of the two; where nobody has worked that out yet, what `find` finds. `None` while another file is at it: whoever comes meanwhile makes his parser himself, and
    /// goes on to one that nobody is at. (At a build's start all files come to the same constants, one after the other, at one moment. If each waited there, they'd all go on together.)
    fn known<'a, T>(&self, its: &'a OnceLock<T>, find: impl FnOnce() -> T) -> Option<&'a T> {
        its.get().or_else(|| {
            let _mine = self.at_it.try_lock().ok()?;
            Some(its.get_or_init(|| slean_base::mem::for_the_process(find)))
        })
    }
}

/// What a file has of an imported module, as far as that says which code a name has there: the module's data and its IR declarations, by the
/// addresses of these persistent objects (0 where it has no such declarations), its world (spec 015 FR73), and whether it's of Lean's own
/// library (FR74). The world alone doesn't say it: a file that imports a module without `meta` has the same world for it as one that imports
/// it with, and only the types of its functions.
#[derive(Clone, Copy)]
struct HasOf {
    data: usize,
    ir: usize,
    world: World,
    leans: bool,
}

/// spec 015 FR36: the codes of the module of which a file has `of`, kept for the process until regions are released
/// ([`ByAddr::forgetting`]: a code can hold objects that lie in them).
fn codes_of(of: HasOf) -> Arc<ModuleCodes> {
    type Codes = FxMap<(usize, World, bool), Arc<ModuleCodes>>;
    static C: OnceLock<RwLock<ByAddr<Codes>>> = OnceLock::new();
    let all = C.get_or_init(|| RwLock::new(ByAddr::forgetting()));
    let its = (of.ir, of.world, of.leans);
    let known = {
        let all = all.read().unwrap();
        all.get(of.data).and_then(|codes| codes.get(&its).cloned())
    };
    known.unwrap_or_else(|| {
        slean_base::mem::for_the_process(|| {
            let mut all = all.write().unwrap();
            let codes = all.current().entry(of.data).or_default();
            codes.entry(its).or_default().clone()
        })
    })
}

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
    /// spec 023 FR120: what each imports; `None` of one whose data is no file's, or a pack's ([`seen_versions`]).
    listed: Vec<Option<Arc<[Listed]>>>,
    /// spec 015 FR96: which of them are there only by their code: what a `meta` import runs, of modules whose declarations
    /// the file doesn't have. None in a file outside the module system.
    only_code: Vec<bool>,
    /// spec 015 FR74: which of them are Lean's own library's ([`LeanEnv::whose_modules`]). The names in the bodies of
    /// these are the library's functions ([`Code::names`]).
    leans: Vec<bool>,
    /// spec 003 FR25: whether each is the toolchain's own, Lean's library's or Lake's: slean's program has its code.
    toolchains: Vec<bool>,
    /// spec 015 FR73: the functions' names that several of them have, each with all that have it. The environment gives
    /// the first one's.
    shared: FxMap<FnId, Vec<u32>>,
    /// spec 015 FR78: what each has of others, and the functions that it names where others take names from it, once asked
    /// for ([`Modules`]); and where their files are ([`LeanEnv::on_disk`]).
    had: RwLock<FxMap<Name, Arc<Had>>>,
    named: RwLock<FxMap<Name, Arc<Named>>>,
    files: OnceLock<slean_lean::elab::import::FilesRead>,
    /// spec 015 FR78: what the files say of the modules that these import and that an import of the module system hides,
    /// once asked for; `None` of one whose files aren't there.
    hidden: RwLock<FxMap<Name, Option<Arc<Hidden>>>>,
    /// spec 015 FR92: whether one of users' that is a symbol of this process has a name twice, once asked for
    /// ([`LeanEnv::some_have_two`]).
    have_two: OnceLock<bool>,
    /// spec 015 FR36: each one's codes, once a function of it is looked up ([`LeanEnv::codes_in`]).
    codes: Vec<OnceLock<Option<Arc<ModuleCodes>>>>,
    /// spec 015 FR74: the pack the library was read from, its path and content id; `None` where it
    /// is in none.
    pack: Option<(Arc<std::path::Path>, PackKey)>,
    /// Their names' indices, once a module is looked up by its name ([`LeanEnv::place`]).
    places: OnceLock<FxMap<FnId, u32>>,
    /// spec 015 FR77: the libraries that the run which made these imports loaded in memory: their modules'
    /// functions run there. (Those of the shared libraries it loaded too run as native code.)
    library: Option<Arc<Library>>,
    /// spec 003 FR25: the objects that have each one's native code, once asked for, with the generation of
    /// the process's initializers then ([`LeanEnv::objects_of`]).
    objects: slean_base::sync::Mutex<FxMap<u32, (u64, ModuleObjects)>>,
    /// spec 003 FR25: what those of users' export definitions under, once asked for ([`LeanEnv::exports`]).
    exports: OnceLock<Exports>,
    /// spec 003 FR25: what the code of the process's libraries gets by its names, once asked for, with the generation of the
    /// process's initializers then ([`LeanEnv::names_of_libraries`]).
    names: slean_base::sync::Mutex<Option<(u64, Option<Arc<NamesOfLibraries>>)>>,
    /// spec 015 FR101: what is kept of them with what their initializers gave, once one ran.
    kept: slean_base::sync::Mutex<Option<Arc<Users>>>,
    /// spec 012 FR8: whether a function is Lean's own here, of those that were asked for ([`LeanEnv::has_leans`]).
    has_leans: RwLock<FxMap<FnId, bool>>,
    /// spec 015 FR36: the codes of these imports' functions that the process or one of its sessions has found, where several sessions have the one import
    /// ([`slean_ir_know_imports`]). (A code can hold objects that lie in the imports' regions.)
    codes_found: OnceLock<slean_rt::containers::regions::Kept<Box<CodesFound>>>,
}

/// The codes of some imports' functions, or of their boxed versions, that somebody has found. What nobody finds isn't here, nor what's the file's own or its
/// session's: that can be another thing in another file.
type CodesFound = Shares<(FnId, bool), Arc<Code>>;

/// spec 003 FR25: what the code of the libraries that this process has gets by the names in C that a declaration can have.
struct NamesOfLibraries {
    /// Each library that has a module's code, with that ([`abi::Object::gets`]).
    each: Vec<(abi::Object, Vec<(String, abi::Got)>)>,
    /// Whether by every such name its code gets the declaration that has it ([`LeanEnv::is_anothers`]), so no function need be
    /// asked about.
    clear: bool,
    /// The functions found to call nothing else than they mean ([`LeanEnv::calls_another`]).
    known: slean_base::sync::Mutex<slean_ir::code::FxSet<FnId>>,
}

// SAFETY: the addresses are only compared.
unsafe impl Send for NamesOfLibraries {}
// SAFETY: as above.
unsafe impl Sync for NamesOfLibraries {}

impl NamesOfLibraries {
    /// What the code of `library` gets by the name `c`: nothing where it doesn't use that name, more than one thing where places in it
    /// lead to different ones.
    fn gets(&self, library: &abi::Object, c: &str) -> impl Iterator<Item = abi::Got> {
        let of = self.each.iter().find(|(of, _)| of == library);
        let gets = of.map_or(&[][..], |(_, gets)| gets);
        let from = gets.partition_point(|(name, _)| name.as_str() < c);
        let its = gets[from..].iter().take_while(move |(name, _)| name == c);
        its.map(|(_, got)| *got)
    }
}

/// spec 015 FR101: the modules of an import but for those of Lean's own library, as [`initialized`] keeps them.
struct Users {
    /// The place of each among the imports, and its world.
    modules: FxMap<FnId, (u32, World)>,
    /// The functions' names that several modules have ([`Imports::shared`]).
    shared: slean_ir::code::FxSet<FnId>,
    /// Their files' (spec 003 FR17: nobody reads it any more once the program has freed regions).
    code: slean_rt::containers::regions::Kept<
        slean_lean::compiler_ir::compiler::init_attr::ImportedCode,
    >,
}

impl initialized::Builds for Users {
    fn world(&self, m: FnId) -> Option<World> {
        self.modules.get(&m).map(|(_, world)| *world)
    }

    fn is_shared(&self, f: &Name) -> bool {
        let is = |f: &Name| self.shared.contains(&intern(&f.plain()));
        is(f) || f.last_str() == Some("_boxed") && is(&f.prefix())
    }

    fn declared(&self, m: FnId, f: &Name) -> Option<Arc<slean_ir::types::Decl>> {
        let (at, _) = self.modules.get(&m)?;
        let code = self.code.current()?;
        let d = code.declaration(*at as usize, &name_obj(intern(f)))?;
        // (as the module's file has it, not kept: what [`decoded_decl`] keeps is what an environment says of it)
        let d = Decoder::new().decl(LiveObj(raw(d.as_obj())), None);
        d.ok().map(Arc::new)
    }

    fn initializer(&self, m: FnId, c: &Name) -> Option<Name> {
        let (at, _) = self.modules.get(&m)?;
        let code = self.code.current()?;
        let by = code.initializer(*at as usize, &name_obj(intern(c)))?;
        Some(decode_name(by.as_obj()))
    }
}

/// A module that an environment doesn't import, and one of its modules does ([`Imports::hidden`]).
struct Hidden {
    /// Whether it's of the module system, and its imports ([`OnDisk::imports`]).
    imports: (bool, Vec<(Name, [bool; 3])>),
    /// Whether it's one of Lean's own library.
    leans: bool,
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
    /// Each, with a module that exports a definition under it.
    all: FxMap<String, u32>,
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

    /// Whether the function that an extern names `c` may be another one where it is called.
    fn may_be_anothers(&self, c: &str) -> bool {
        self.shared.contains(c) || self.is_of_maths(c)
    }

    /// Whether what calls the function with the name `c` in C may call another one, as a C compiler makes such calls.
    fn is_of_maths(&self, c: &str) -> bool {
        self.maths.is_some() && abi::LIBM_NATIVES.contains(&c)
    }
}

/// spec 003 FR25: the objects of this process with the native code of an imported module.
#[derive(Clone, Default)]
struct ModuleObjects {
    /// The one whose initializer this process runs, so that its variables are the module's.
    first: Option<abi::Object>,
    /// That one, when it is the only one. Of several, nothing says which one's functions are the module's.
    only: Option<abi::Object>,
    /// spec 002 FR36: slean's program, for a module of a package that this tool hides, as Lake's in `lean`
    /// ([`abi::is_a_tools`]), once a file has loaded that package's library. The module's initializer has set its `[init]`
    /// constants; its functions are run from their definitions, as before the library was loaded.
    set: Option<abi::Object>,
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
/// modules it imports. Its version is where its data and its IR declarations were read from: a pack, by
/// the number given to its content ([`slean_lean::env::pack_read::pack_numbers`]), else the persistent
/// object itself. `None`, and no imports, when either is not known.
///
/// Every thread's first lookups in the environment of a new import come here, beside imports that
/// add to the tables read: no lock is held while another is taken.
fn seen_versions(
    modules: &[Option<ReadModule<'_>>],
) -> Vec<(Option<(ReadFrom, ReadFrom)>, Arc<[Listed]>)> {
    use lean_types::lean::environment::ModuleDataApi as _;
    use lean_types::lean::setup::ImportApi as _;
    // What a module's data lists as its imports, by the data's address.
    static IMPORTS: OnceLock<RwLock<ByAddr<Arc<[Listed]>>>> = OnceLock::new();
    let listed = IMPORTS.get_or_init(Default::default);
    let objects: Vec<&LObj> = modules
        .iter()
        .flatten()
        .flat_map(|(data, decls)| [data.as_obj(), decls.as_obj()])
        .collect();
    let packs = slean_lean::env::pack_read::pack_numbers(&objects);
    let mut read_from = objects.iter().zip(packs).map(|(o, pack)| match pack {
        Some(n) => Some(ReadFrom::Pack(n)),
        None => is_persistent(o).then(|| ReadFrom::Object(o.addr())),
    });
    let versions: Vec<Option<(ReadFrom, ReadFrom)>> = modules
        .iter()
        .map(|m| {
            let (_, decls) = m.as_ref()?;
            let (data, ir) = (read_from.next()?, read_from.next()?);
            // (an array of no declarations made by the import)
            let none = || decls.is_empty().then_some(ReadFrom::Nowhere);
            Some((data?, ir.or_else(none)?))
        })
        .collect();
    let known: Vec<Option<Arc<[Listed]>>> = {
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
                    let imports = data.imports().iter().map(|i| Listed {
                        module: name_id(i.module().as_obj()),
                        meta: i.is_meta(),
                    });
                    let imports: Arc<[Listed]> = imports.collect();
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
        slean_base::mem::for_the_process(|| {
            for (at, imports) in listed_now {
                // (lists of the process's own)
                listed.insert(at, imports.iter().copied().collect());
            }
        });
    }
    seen
}

/// Whether the name object `o` has the parts of `n`, compared without allocating: `str` (tag 1) and `num` (tag 2) have the prefix in
/// field 0 and the last part in field 1. (Its hash is who asks' affair: [`slean_ir::code::interned_as`] goes by it.)
fn name_obj_eq(o: &LObj, n: &Name) -> bool {
    let mut o = o;
    for part in n.parts().rev() {
        let Some(ctor) = o.ctor() else {
            return false;
        };
        let v = ctor.field(1);
        let same = match (ctor.tag(), part) {
            // (spec 003 FR31: a module's file can have something else there, which no name has)
            (1, part) => v.is_string() && part.as_bytes() == Some(str_bytes(v)),
            (2, part) => {
                is_number(v) && lean_types::names::number_of(Nat::cast_ref(v)).part() == part
            }
            _ => false,
        };
        if !same {
            return false;
        }
        o = ctor.field(0);
    }
    o.is_scalar()
}

/// Whether `v` is a number: a small one, or a big number's object. (spec 003 FR31: what a module's file has as a name's number
/// may be anything.)
fn is_number(v: &LObj) -> bool {
    v.is_scalar() || v.tag() == Some(slean_rt::lean::LeanMPZ)
}

/// The function id of the (borrowed) Lean `Name` object `o`, which is decoded only when its name is seen for the first time.
fn name_id(o: &LObj) -> FnId {
    let hash = slean_rt::containers::name::hash_of(o);
    let known = slean_ir::code::interned_as(hash, |n| name_obj_eq(o, n));
    known.unwrap_or_else(|| intern(&decode_name(o)))
}

/// The function's name that the (borrowed) Lean `Name` object `o` is, for a question that many names are asked of once: one that has no id gets none by that
/// ([`name_id`]), for that's there for good.
fn name_for_now(o: &LObj) -> Name {
    let hash = slean_rt::containers::name::hash_of(o);
    let known = slean_ir::code::interned_as(hash, |n| name_obj_eq(o, n));
    known.map_or_else(|| decode_name(o), |id| name_of(id).clone())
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
/// name object again cost a search of the interned names); `names`, which functions the names in its
/// body are.
fn lazy_code(
    d: &LObj,
    known: Option<FnId>,
    names: Meaning<'_>,
    is_extern: impl FnOnce() -> bool,
) -> Result<Code, String> {
    let name = name_of(known.unwrap_or_else(|| name_id(decl_name_obj(d))));
    // (which file an imported one is of, the object doesn't say)
    let (whose, imported) = (name.clone(), is_persistent(d));
    let wrong = move |e: String| match imported {
        true => format!("failed to read the code of '{whose}': {e}"),
        false => e,
    };
    let sig = Decoder::new()
        .decl_signature(LiveObj(raw(d)), Some(name.clone()))
        .map_err(|e| wrong(e.to_string()))?;
    let is_seen_alone = sig.is_extern && !is_extern();
    let sig = match is_seen_alone {
        true => sig.as_no_extern(),
        false => sig,
    };
    // spec 003 FR21: the body may be decoded on another thread (a compile thread's), and the closure
    // dropped there: the `Decl` crosses marked multi-threaded.
    let r = Shared::new(d.clone());
    let decl_name = sig.name.clone();
    let decl = move || {
        Decoder::new()
            .decl(LiveObj(raw(r.get())), Some(decl_name.clone()))
            .map_err(|e| e.to_string())
    };
    Code::read(sig, d.addr(), names, decl, wrong)
}

/// spec 043 FR34: the run is given whatever the code names of the file's own function that has the declaration `d`: no import's code comes to that.
/// (Once for each declaration, as [`LOCAL_CODES`] has the code from then on.)
fn gives_what_it_names(d: &LObj) {
    let is_known = LOCAL_CODES.with(|c| {
        let codes = c.0.read().unwrap();
        codes
            .get(d.addr())
            .is_some_and(|(codes, _)| codes.contains_key(&HERE))
    });
    if is_known {
        return;
    }
    abi::without_heartbeats(|| match Decoder::new().decl(LiveObj(raw(d)), None) {
        Ok(slean_ir::types::Decl::Fdecl { body, .. }) => {
            let mut named = Vec::new();
            body.callees(&mut named);
            named.iter().for_each(is_given);
        }
        Ok(slean_ir::types::Decl::Extern { .. }) => {}
        Err(_) => asked::everything("a function whose code can't be read"),
    });
}

/// The code of the (borrowed) `Decl` object `d` in the world `world` of its module ([`HERE`] for
/// the current module's), compiling it on first use; `known` is the function it was found for, if
/// any, and `names` which functions its body's names are (see [`lazy_code`]). `is_extern`: as [`decoded_decl`] asks it.
fn decl_code(
    d: &LObj,
    known: Option<FnId>,
    world: World,
    names: Meaning<'_>,
    is_extern: impl FnOnce() -> bool,
) -> Arc<Code> {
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
    if persistent && !slean_base::mem::is_for_the_process() {
        return slean_base::mem::for_the_process(|| decl_code(d, known, world, names, is_extern));
    }
    let code = lazy_code(d, known, names, is_extern).unwrap_or_else(|e| match persistent {
        true => interp::unreadable(e),
        false => interp::throw(format!(
            "decoding the IR of {}: {e}",
            name_of(name_id(decl_name_obj(d)))
        )),
    });
    let code = kept_apart(code, world);
    if persistent {
        let mut codes = persistent_codes().write().unwrap();
        let worlds = codes.current().entry(addr).or_default();
        worlds.entry(world).or_insert(code).clone()
    } else {
        LOCAL_CODES.with(|c| {
            let mut c = c.0.write().unwrap();
            if c.current().len() >= LOCAL_CODES_MAX {
                c.empties();
            }
            let (worlds, _) = (c.current())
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

/// The key of a code decoded from a pack: its pack ([`slean_ir::packobj::PackSrc::serial`]), its row
/// and the world of its module.
type PackCodeKey = (slean_base::serial::Serial, u32, World);

/// spec 015 FR64: the codes decoded from imported declarations' pack rows, never dropped (as a
/// persistent `Decl` object is not). spec 015 FR73: a pack's key is its content's, the same for a
/// module built again after an edit of a module it imports only, so the world is part of it.
static PACK_CODES: Shares<PackCodeKey, Arc<Code>> = Shares::new();

/// spec 015 FR64: the code of the IR declaration `name` at value row `d` of the pack at `path`
/// (`id` at the import) in the world `world` of its module, the names in whose body are `names`,
/// decoded from the row; `None` when the pack there now is another, or the row holds another
/// declaration.
fn pack_code_at(
    path: &Arc<std::path::Path>,
    id: PackKey,
    d: u32,
    name: Name,
    world: World,
    names: Meaning<'_>,
    is_extern: impl FnOnce() -> bool,
) -> Option<Arc<Code>> {
    let src = decoded_pack(path, id)?;
    let key = (src.serial(), d, world);
    let known = PACK_CODES.get(&key);
    if known.is_some() {
        return known;
    }
    if !slean_base::mem::is_for_the_process() {
        return slean_base::mem::for_the_process(|| {
            pack_code_at(path, id, d, name, world, names, is_extern)
        });
    }
    let code = slean_ir::packobj::pack_decl_code(&src, d, name.clone(), names, is_extern())
        .unwrap_or_else(|e| interp::unreadable(e))?;
    let new = kept_apart(code, world);
    Some(PACK_CODES.change(key, |its| its.or_insert(new).clone()))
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
    let name = name_of(f).plain();
    use lean_types::ProdApi as _;
    use lean_types::lean::environment::ModuleDataApi as _;
    use slean_lean::env::pack_read::{built, find_deferred};
    static DECL_MAP_EXT: OnceLock<FnId> = OnceLock::new();
    let ext = DECL_MAP_EXT.get_or_init(|| intern(&CodeExt::Functions.name().into()));
    let whose = slean_lean::env::fs_view::Whose::TheFiles;
    let parts = slean_lean::env::module_data::read_ir_parts_of_mod(name_obj(module), whose);
    let parts = parts.ok()?;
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
                let (path, id, d) = found?;
                pack_code_at(&path, id, d, name.clone(), ALONE, LEANS, || true)?
            }
            None => {
                let decls = lean_obj::LArray::<IrDecl>::from_obj(built(entries).into_obj());
                let d = slean_lean::compiler_ir::compiler::ir::compiler_m::find_at_sorted_q_ref(
                    &decls, &decl_name,
                )?;
                decl_code(d.as_obj(), Some(intern(&name)), ALONE, LEANS, || true)
            }
        };
        (!code.is_extern).then_some(code)
    })
}

/// spec 015 FR74: the names in the code of Lean's own library are the library's functions.
const LEANS: Meaning<'static> = Meaning::Of(Some(Owner::Library));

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
/// call ([`Env::owned`]): neither `Send` nor `Sync`. (The program may have freed the environment when the interpreter goes: spec 003 FR17.)
pub struct Owned(slean_base::regions::Kept<(LeanEnvironment, Options)>);

impl Owned {
    fn both(&self) -> &(LeanEnvironment, Options) {
        self.0.held().expect("held until it's dropped")
    }
}

impl Objects for Owned {
    fn env(&self) -> &LeanEnvironment {
        &self.both().0
    }

    fn opts(&self) -> &Options {
        &self.both().1
    }
}

/// Held marked multi-threaded (atomic counts), for compiled code, which any thread runs, and for
/// a session's other threads ([`Env::shared`]): `Send` and `Sync`.
///
/// A session holds the environments that its program made until it ends ([`slean_ir::interp::forget_session`]), those too that the program has
/// freed since: a [`Kept`](slean_base::regions::Kept), which is forgotten then (spec 003 FR17).
pub struct SharedObjs(slean_base::regions::Kept<(Shared<LeanEnvironment>, Shared<Options>)>);

impl SharedObjs {
    fn of(env: &LeanEnvironment, opts: &Options) -> SharedObjs {
        SharedObjs(slean_base::regions::Kept::of(|| {
            (Shared::new(env.clone()), Shared::new(opts.clone()))
        }))
    }

    fn both(&self) -> &(Shared<LeanEnvironment>, Shared<Options>) {
        self.0.held().expect("held until it's dropped")
    }
}

impl Objects for SharedObjs {
    fn env(&self) -> &LeanEnvironment {
        self.both().0.get()
    }

    fn opts(&self) -> &Options {
        self.both().1.get()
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

/// Its modules, by their places among the imports.
impl<O: Objects> Modules for LeanEnv<O> {
    type Module = u32;

    fn having(&self, f: &Name) -> Vec<u32> {
        let mut all = match self.imports().shared.get(&intern(f)) {
            Some(all) => all.clone(),
            None => (self.imported_module(f).iter())
                .map(|m| m.idx as u32)
                .collect(),
        };
        // The boxed version of a function is in its module, which need not list its name.
        if f.last_str() == Some("_boxed") {
            let mut of = self.having(&f.prefix());
            of.retain(|m| {
                let there = || self.find_decl_at(intern(f), false, Some(u64::from(*m)));
                !all.contains(m) && there().is_some()
            });
            all.extend(of);
            all.sort_unstable();
        }
        all
    }

    fn has_boxed(&self, m: u32, f: &Name) -> Result<bool, String> {
        use slean_ir::types::{Callable as _, has_boxed_version};
        let d = self.find_decl_at(intern(f), false, Some(u64::from(m)));
        let d = d.and_then(|d| signature_of(d.as_obj(), || self.is_extern_in(m, f)));
        Ok(d.is_some_and(|d| has_boxed_version(d.params(), d.result_type(), d.ext())))
    }

    fn name_of(&self, m: u32, _: &Name) -> Result<Option<Name>, String> {
        Ok(Some(name_of(self.name_at(m)).clone()))
    }

    fn had_by(&self, m: &Name) -> Result<Arc<Had>, String> {
        let had = &self.imports().had;
        if let Some(known) = had.read().unwrap().get(m) {
            return Ok(known.clone());
        }
        let every = self.imports_of(m).is_some_and(|(is_module, _)| !is_module);
        let imports = |m: &Name| Ok(self.imports_of(m).map(|(_, imports)| imports));
        let of = Arc::new(meant::had(m, every, &mut { imports })?);
        had.write().unwrap().insert(m.clone(), of.clone());
        Ok(of)
    }

    fn named_by(&self, m: &Name) -> Result<Arc<Named>, String> {
        let named = &self.imports().named;
        if let Some(known) = named.read().unwrap().get(m) {
            return Ok(known.clone());
        }
        let of = self.on_disk(m).and_then(|m| m.named().ok());
        // (nothing says what one names whose files aren't there any more)
        let of = Arc::new(of.unwrap_or(Named {
            any: true,
            ..Named::default()
        }));
        named.write().unwrap().insert(m.clone(), of.clone());
        Ok(of)
    }

    fn is_leans_own(&self, m: &Name) -> bool {
        match self.place(intern(m)) {
            Some(i) => self.imports().leans[i as usize],
            None => self.hidden(m).is_some_and(|m| m.leans),
        }
    }
}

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

    /// The imported module that declares `f`, if any: the first one that has the name, unless this says whose it is.
    fn imported_module(&self, f: &Name) -> Option<ImportedModule> {
        match f.owner() {
            None => {}
            Some(Owner::Library) => {
                return self
                    .imported_module(&f.plain())
                    .filter(|m| self.is_leans(m));
            }
            Some(Owner::Module(m)) => {
                let idx = self.place(m)?.into();
                return Some(ImportedModule { idx, name: m });
            }
            Some(Owner::Build(_) | Owner::Unclear(_)) => return None,
        }
        let id = intern(f);
        let memo = || self.module_memo.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((g, m)) = &*memo()
            && *g == id
        {
            return m.clone();
        }
        // (without the lock: a file that can't be read is left from here)
        let found = self.module_with_name(&name_obj(id));
        *memo() = Some((id, found.clone()));
        found
    }

    /// The first imported module that declares something of the name `f`.
    fn module_with_name(&self, f: &LName) -> Option<ImportedModule> {
        let env = self.env();
        let idx = asked::by_code(|| slean_lean::env::environment::get_module_idx_for_q(env, f));
        let i = idx.get()?.to_u64()?;
        let names = slean_lean::env::environment::module_names(env);
        Some(ImportedModule {
            idx: i,
            name: name_id(names.get(i as usize)?.as_obj()),
        })
    }

    /// An imported module's name and its initializer's symbol.
    fn module_init_symbol(&self, m: &ImportedModule) -> (&'static Name, String) {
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
        // (a module of the user's may have the name of one of the toolchain's, whose code slean's program has under these names)
        if !imports.toolchains[m.idx as usize] && abi::stock_defines(&init) && abi::is_sleans(&init)
        {
            objects.retain(|o| !o.is_program());
        }
        if !objects.iter().all(|o| o.is_program())
            && let Some(others) = self.exports().initializers.get(&init)
        {
            let init_of = |&idx: &u32| {
                let names = slean_lean::env::environment::module_names(self.env());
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
        let is_a_tools = |o: &abi::Object| o.is_program() && abi::is_a_tools(&init);
        let objects = match first.as_ref().is_some_and(is_a_tools) {
            true => ModuleObjects {
                set: first,
                ..Default::default()
            },
            false => ModuleObjects {
                first: first.clone(),
                only: first.filter(|_| objects.len() == 1),
                set: None,
            },
        };
        let mut all = imports.objects.lock().unwrap();
        all.insert(at, (now, objects.clone()));
        objects
    }

    /// spec 003 FR25: what the modules it imports export definitions under.
    fn exports(&self) -> &Exports {
        let imports = self.imports();
        if let Some(its) = imports.exports.get() {
            return its;
        }
        // (before anybody waits for it: a file that can't be read is left from here, spec 015 FR128)
        let its = self.sees_exports();
        imports.exports.get_or_init(|| {
            its.log();
            its
        })
    }

    /// [`LeanEnv::exports`], read now.
    fn sees_exports(&self) -> Exports {
        let imports = self.imports();
        let mut exports = Exports::default();
        // (spec 015 FR77: what a library in memory exports is no symbol of this process)
        let names = slean_lean::env::environment::module_names(self.env());
        let in_memory = |i: usize| {
            let library = imports.library.as_ref().zip(names.get(i));
            library.is_some_and(|(l, m)| l.has(name_of(name_id(m.as_obj()))))
        };
        let users = |(i, leans): (usize, &bool)| (!leans && !in_memory(i)).then_some(i);
        for i in imports.leans.iter().enumerate().filter_map(users) {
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
                } else if exports.all.insert(name.to_string(), i as u32).is_some()
                    || name.starts_with(slean_base::symbol::OF_A_PACKAGE)
                {
                    exports.shared.insert(name.to_string());
                }
                if exports.anyones.is_none() && abi::is_called_by_any(name) {
                    exports.anyones = Some(name.to_string());
                }
            }
        }
        exports
    }

    /// spec 003 FR25: what the code of the process's libraries gets by its names ([`NamesOfLibraries`]). `None` where nothing says
    /// it of one of them: any of its functions may call another one than it means.
    fn names_of_libraries(&self) -> Option<Arc<NamesOfLibraries>> {
        let now = slean_base::natives::initializers_generation();
        let mut known = self.imports().names.lock().unwrap();
        if let Some((then, names)) = &*known
            && *then == now
        {
            return names.clone();
        }
        let names = self.read_names_of_libraries().inspect_err(|library| {
            slean_base::logln!(
                "native-names",
                "{library}: nothing says what that library calls, so every function runs by its definition"
            )
        });
        let names = names.ok().map(Arc::new);
        *known = Some((now, names.clone()));
        names
    }

    /// [`LeanEnv::names_of_libraries`], read; the library of which nothing says it.
    fn read_names_of_libraries(&self) -> Result<NamesOfLibraries, String> {
        let exported = &self.exports().all;
        let is_users =
            |c: &str| c.starts_with(slean_base::symbol::OF_A_PACKAGE) || exported.contains_key(c);
        let is_one = |c: &str| is_users(c) || abi::may_be_leans(c);
        let initializes = |c: &str| c.contains("initialize_");
        let mut each = Vec::new();
        for library in abi::Object::libraries() {
            let gets = library.gets(|c| is_one(c) || initializes(c));
            let mut gets = gets.ok_or_else(|| library.file().display().to_string())?;
            // (one without a module has C code alone, and nothing says what that means by a name)
            let may_be_its = |got: &abi::Got| got.is_none_or(|got| library.has(got));
            if gets
                .iter()
                .any(|(c, got)| initializes(c) && may_be_its(got))
            {
                gets.retain(|(c, _)| is_one(c));
                each.push((library, gets));
            }
        }
        let prefixes = self.prefixes();
        let mut clear = true;
        for (library, gets) in &each {
            for (c, got) in gets {
                // (one that isn't mangled and that no user has: most often it leads to Lean's)
                let is_leans = || !c.starts_with("l_") && got.is_some_and(|p| abi::is_leans(p));
                if !is_users(c) && is_leans() {
                    continue;
                }
                let modules = self.declared_as(c, &prefixes);
                if modules.iter().any(|m| self.is_anothers(*got, m)) {
                    slean_base::logln!(
                        "native-names",
                        "`{c}`: {} gets {} by that name than the declaration that has it: every function that calls it there \
                         runs by its definition",
                        library.file().display(),
                        got.map_or(
                            "something else, for all that is known,",
                            |_| "something else"
                        )
                    );
                    clear = false;
                }
            }
        }
        Ok(NamesOfLibraries {
            each,
            clear,
            known: Default::default(),
        })
    }

    /// What the mangled names of the declarations of the module `idx` begin with.
    fn prefix_of(&self, idx: u64) -> String {
        use slean_lean::compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_by_idx_q;
        let package = environment_get_module_package_by_idx_q(self.env(), &Nat::from_u64(idx));
        slean_base::symbol::package_prefix(package.get().map(|p| p.as_str()))
    }

    /// [`LeanEnv::prefix_of`] the imported modules, each once.
    fn prefixes(&self) -> Vec<String> {
        let users = self.imports().leans.iter().enumerate();
        let users = users.filter(|(_, leans)| !**leans);
        let users = users.map(|(i, _)| self.prefix_of(i as u64));
        let mut all: Vec<String> = users.collect();
        all.push(slean_base::symbol::package_prefix(None));
        all.sort_unstable();
        all.dedup();
        all
    }

    /// spec 003 FR25: the modules of the imported declarations that have the name `c` in C, themselves or their boxed versions: a
    /// mangled name, or one that a definition is exported under, a user's (by several modules: [`Exports::shared`]) or one of Lean's
    /// own library (where a user's has that name too, nothing runs by its library's code: [`Exports::anyones`]). There can be more
    /// than one: `l_f___boxed` is `f`'s boxed version, and a function that somebody called `f._boxed`; and `lp_a___x` is `_x` in
    /// the package `a`, and `x` in `a_`. (`prefixes`: [`LeanEnv::prefixes`].)
    fn declared_as(&self, c: &str, prefixes: &[String]) -> Vec<ImportedModule> {
        let exported = self.exports().all.get(c).and_then(|&idx| {
            let names = slean_lean::env::environment::module_names(self.env());
            let name = name_id(names.get(idx as usize)?.as_obj());
            let idx = u64::from(idx);
            Some(ImportedModule { idx, name })
        });
        let by_leans = || {
            let f = slean_ir::jit::plugin::leans(c).unwrap_or_else(|e| interp::unreadable(e))?;
            self.imported_module(&f)
        };
        let is_symbol = c.starts_with("l_") || c.starts_with(slean_base::symbol::OF_A_PACKAGE);
        let exported = exported.or_else(|| (!is_symbol).then(by_leans).flatten());
        let unboxed = slean_base::symbol::unboxed(c);
        let mangled = [c]
            .into_iter()
            .chain((unboxed != c).then_some(unboxed))
            .flat_map(|c| {
                prefixes.iter().filter_map(move |prefix| {
                    let f = Name::demangle(c.strip_prefix(prefix.as_str())?)?;
                    let module = self.imported_module(&f)?;
                    (self.prefix_of(module.idx) == *prefix).then_some(module)
                })
            });
        exported.into_iter().chain(mangled).collect()
    }

    /// spec 003 FR25: whether `got`, which a library's code gets by the name in C of a declaration of the module `module`, is
    /// something else, or may be: of a user's declaration, whatever isn't in the object that has its module's code; of one of
    /// Lean's, [`abi::is_leans`] says it. (Nothing at all is too: a call of it would end the process.)
    fn is_anothers(&self, got: abi::Got, module: &ImportedModule) -> bool {
        let Some(got) = got.filter(|got| !got.is_null()) else {
            return true;
        };
        match self.is_leans(module) {
            true => !abi::is_leans(got),
            false => !(self.objects_of(module).first).is_some_and(|o| o.has(got)),
        }
    }

    /// spec 003 FR25: whether the code of the imported declaration `f`, or code that it calls, gets something else than it means
    /// by a name in C ([`LeanEnv::gets_another`]), as far as the definitions here say what it means: `true` where they do not, or
    /// where two modules declare one name. `f`'s own name is one of those: its boxed version calls it by that, and a constant's
    /// initializer sets it. (Lean's library calls nothing of a user's; an `[init]` constant is only read.)
    fn calls_another(&self, f: &Name, names: &NamesOfLibraries) -> bool {
        use slean_ir::types::{Callable as _, Decl};
        if !self.imports().shared.is_empty() {
            return true;
        }
        let known = |g: FnId| names.known.lock().unwrap().contains(&g);
        let mut todo = Vec::from_iter((!known(intern(f))).then(|| f.clone()));
        let mut seen: slean_ir::code::FxSet<FnId> = todo.iter().map(intern).collect();
        while let Some(g) = todo.pop() {
            // (its module first: a name that no import has would be waited for, [`Env::waits_for`])
            let module = self.imported_module(&g);
            let Some((module, d)) = module.and_then(|m| Some((m, self.decoded(&g)?))) else {
                return true;
            };
            if self.is_leans(&module) {
                continue;
            }
            let library = self.objects_of(&module).first;
            if self.gets_another(names, library.as_ref(), &g) {
                return true;
            }
            if self.has_init_attr(&g) {
                continue;
            }
            let mut used = Vec::new();
            match &*d {
                Decl::Fdecl { body, .. } => body.callees(&mut used),
                // (C code of its own, or a function of a module read without its definitions)
                Decl::Extern { .. } if d.names_in_c().is_none() || !self.is_extern(&g) => {
                    return true;
                }
                Decl::Extern { .. } => {}
            }
            // (`g._boxed` is `g`'s boxed version, or a function that has that name of its own)
            let of_boxed = |h: Name| match h.last_str() {
                Some("_boxed") if self.imported_module(&h).is_some() => vec![h.prefix(), h],
                Some("_boxed") => vec![h.prefix()],
                _ => vec![h],
            };
            let mut here = slean_ir::code::FxSet::default();
            for h in used.into_iter().flat_map(of_boxed) {
                if !here.insert(intern(&h)) {
                    continue;
                }
                if self.gets_another(names, library.as_ref(), &h) {
                    return true;
                }
                if seen.insert(intern(&h)) && !known(intern(&h)) {
                    todo.push(h);
                }
            }
        }
        names.known.lock().unwrap().extend(seen);
        false
    }

    /// spec 003 FR25: whether the code in `library` gets something else than the imported declaration `f` by its name in C, or by
    /// that of its boxed version ([`LeanEnv::is_anothers`]); `true` where nothing says what `f` is. The function that an extern
    /// names is whichever has that name, but for two definitions exported under it; and a call of a function that is exported
    /// under the name of one of the math library is one of that, whatever has the name ([`Exports::may_be_anothers`]).
    fn gets_another(
        &self,
        names: &NamesOfLibraries,
        library: Option<&abi::Object>,
        f: &Name,
    ) -> bool {
        use slean_ir::types::Callable as _;
        let module = self.imported_module(f);
        let Some((module, d)) = module.and_then(|m| Some((m, self.signature_alone(f)?))) else {
            return true;
        };
        let gets_another = |c: &str| {
            library.is_some_and(|library| {
                let mut gets = names.gets(library, c);
                gets.any(|got| self.is_anothers(got, &module))
            })
        };
        let stem = self.symbol_stem(f);
        let boxed = slean_base::symbol::boxed(&stem);
        let exports = self.exports();
        let own = match (d.names_in_c(), d.ext()) {
            (Some(c), _) => exports.may_be_anothers(c),
            (None, Some(ext)) if !slean_ir::types::is_opaque(ext) => false,
            _ => {
                let c = self.export_name(f).unwrap_or(stem);
                exports.is_of_maths(&c) || gets_another(&c)
            }
        };
        own || gets_another(&boxed) || self.has_two(f)
    }

    /// Whether `f` is an `@[extern]`, which its declaration has the C function of. That one doesn't say it: a module of the module system
    /// has `.extern` in its `.olean` for a definition too, whose body is in its `.ir`, with the name that it's exported under where an
    /// extern has that of its C function (`declMapExt`'s `exportEntriesFnEx?`). Anyone chooses that name.
    fn is_extern(&self, f: &Name) -> bool {
        match self.imported_module(f) {
            Some(m) => self.is_extern_in(m.idx as u32, f),
            None => slean_lean::compiler_ir::compiler::extern_attr::is_extern(
                self.env().clone(),
                name_obj(intern(f)),
            ),
        }
    }

    /// [`LeanEnv::is_extern`] of the function `f` of the module at `m`: by that one's own attributes, and for one that's exported too by
    /// its boxed version. A definition can get the attribute later, and then its declaration has the same form. But Lean's compiler makes a
    /// boxed version of each function that's an `@[extern]` when it's compiled, and a file sees the code of what has that name.
    fn is_extern_in(&self, m: u32, f: &Name) -> bool {
        use slean_lean::compiler_ir::compiler::{export_attr::is_exported_in, extern_attr};
        let f = intern(&f.plain());
        let (module, name) = (Nat::from_u64(m.into()), name_obj(f));
        // (what the code of a function comes to: whoever was given that one is told of it)
        if !asked::by_code(|| extern_attr::is_extern_in(self.env(), &module, &name)) {
            return false;
        }
        let as_module = |boxed| self.find_decl_at(f, boxed, Some(m.into()));
        let is_boxed = || {
            let (b, g) = (as_module(true)?, as_module(false)?);
            let [b, g] = [&b, &g].map(|d| LiveObj(raw(d.as_obj())));
            let b = Decoder::new().decl(b, None).ok()?;
            let g = Decoder::new().without_body(g, None).ok()?;
            Some(slean_ir::jit::boxes(&b, g.name(), &g))
        };
        let is_exported = asked::by_code(|| is_exported_in(self.env(), &module, &name));
        !is_exported || is_boxed().unwrap_or(false)
    }

    /// The declaration of `f`, decoded.
    fn decoded(&self, f: &Name) -> Option<Arc<slean_ir::types::Decl>> {
        decoded_decl(
            self.find_decl(intern(f), false)?.as_obj(),
            self.gives(Owner::Library, f),
            || self.is_extern(f),
        )
    }

    /// That of `f` without its body.
    fn signature_alone(&self, f: &Name) -> Option<Arc<slean_ir::types::Decl>> {
        signature_of(self.find_decl(intern(f), false)?.as_obj(), || {
            self.is_extern(f)
        })
    }

    /// This environment holding its own references, for this thread ([`Owned`]).
    fn owned_copy(&self) -> LeanEnv<Owned> {
        let both = || (self.env().clone(), self.opts().clone());
        LeanEnv::of(Owned(slean_base::regions::Kept::of(both)))
    }

    /// This environment for any thread: its objects marked multi-threaded, as a value given to a
    /// task is ([`SharedObjs`]; spec 015 FR10).
    fn shared_copy(&self) -> LeanEnv<SharedObjs> {
        LeanEnv::of(SharedObjs::of(self.env(), self.opts()))
    }

    fn env(&self) -> &LeanEnvironment {
        self.objs.env()
    }

    fn opts(&self) -> &Options {
        self.objs.opts()
    }

    /// `find_ir_decl` / `find_ir_decl_boxed`: the `Option Decl` of `f`.
    /// The IR declaration of `f` (or of `f._boxed`), found in the module the environment says
    /// declares `f`: the module [`LeanEnv::imported_module`] looked up, which the native lookups
    /// of the same declaration read from its memo (spec 015 FR34: `findInterpDecl`'s own lookup,
    /// then theirs, looked the module up twice for every declaration the interpreter loads).
    fn find_decl(&self, f: FnId, boxed: bool) -> Option<IrDecl> {
        let name = name_of(f);
        match self.imported_module(&name) {
            Some(m) => self.find_decl_at(f, boxed, Some(m.idx)),
            None if self.is_the_files(&name) => self.find_decl_at(f, boxed, None),
            None => None,
        }
    }

    /// Whether a function `f` that no import has is one of the module being elaborated, where that has one: none that is
    /// another's by its name.
    fn is_the_files(&self, f: &Name) -> bool {
        match f.owner() {
            None => true,
            Some(Owner::Module(m)) => m == self.main_module(),
            Some(_) => false,
        }
    }

    /// The name of the module being elaborated.
    fn main_module(&self) -> FnId {
        name_id(slean_lean::env::environment::main_module(self.env()).as_obj())
    }

    /// spec 015 FR96: the function that the file means by the name `f`, in its own code or where it asks for one by that
    /// name: its own, or one of a module whose declarations it has. The environment gives the first module that has a
    /// function of the name, and that can be one which is there only by its code, for what a `meta` import runs.
    fn the_files(&self, f: &Name) -> Name {
        let only_code = &self.imports().only_code;
        let is_here = |m: u32| !only_code[m as usize];
        let given = self.imported_module(f).map(|m| m.idx as u32);
        if f.owner().is_some() || given.is_none_or(is_here) {
            return f.clone();
        }
        if self.find_decl_at(intern(f), false, None).is_some() {
            return f.of(Owner::Module(self.main_module()));
        }
        let others = self.having(f).into_iter().find(|m| is_here(*m));
        others.map_or_else(|| f.clone(), |m| self.function_of(m, f))
    }

    /// [`LeanEnv::find_decl`] in the imported module `idx`, or the current module without one.
    fn find_decl_at(&self, f: FnId, boxed: bool, idx: Option<u64>) -> Option<IrDecl> {
        use slean_lean::compiler_ir::compiler::ir::compiler_m::{
            find_interp_decl_at, find_interp_decl_boxed_at,
        };
        let find = if boxed {
            find_interp_decl_boxed_at
        } else {
            find_interp_decl_at
        };
        let find = |idx| find(self.env(), &name_obj(f), idx);
        match idx.map(Nat::from_u64) {
            Some(idx) => asked::by_code(|| find(Some(&idx))),
            None => find(None),
        }
    }

    /// What the modules this environment imports are, kept with the answers for its header
    /// ([`FoundByImports`]).
    fn imports(&self) -> &Arc<Imports> {
        if let Some(its) = self.imports.get() {
            return its;
        }
        let header = self.env().base().private().header().as_obj();
        let held = |c: &FoundByImports| {
            let c = c.0.read().unwrap();
            c.held(header.addr()).map(|(_, imports)| imports.clone())
        };
        // (an import that was there before the sessions was found out for all of them: spec 033 FR2)
        let known = FOUND_BY_IMPORTS.with(held);
        let known = known.or_else(|| held(FOUND_BY_IMPORTS.of_process()));
        // (before anybody waits for it: a file that can't be read is left from here, spec 015 FR128)
        let its = known.unwrap_or_else(|| {
            let imports = Arc::new(self.sees_imports());
            // (at once: each command's environments ask, and working it out takes longer than most of what they ask it for)
            FOUND_BY_IMPORTS.with(|c| {
                let mut c = c.0.write().unwrap();
                let held = c.hold(header.addr(), (Shared::new(header.clone()), imports));
                held.1.clone()
            })
        });
        self.imports.get_or_init(|| its)
    }

    /// [`LeanEnv::imports`], worked out now.
    fn sees_imports(&self) -> Imports {
        let number = slean_lean::compiler_ir::compiler::init_attr::library_of(self.env());
        let library = slean_ir::library::numbered(number);
        let mut modules = self.seen_modules();
        for m in &mut modules {
            let has = |l: &Arc<Library>| l.has(name_of(m.name));
            if library.as_ref().is_some_and(has) {
                m.library = number;
            }
        }
        let (whose, pack) = self.whose_modules();
        let mut shared: FxMap<FnId, Vec<u32>> = FxMap::default();
        for (i, m) in modules.iter().enumerate() {
            for t in &m.taken {
                let have = shared.entry(t.name).or_insert_with(|| vec![t.by as u32]);
                // (a constant's name can be noted twice, its function's IR has it too)
                if have.last() != Some(&(i as u32)) {
                    have.push(i as u32);
                }
            }
        }
        Imports {
            worlds: slean_ir::code::worlds(&modules),
            listed: modules
                .iter()
                .map(|m| m.version.map(|_| m.imports.clone()))
                .collect(),
            only_code: self.modules_by_code_alone(),
            leans: whose.iter().map(|of| *of == Whose::Library).collect(),
            toolchains: whose.iter().map(|of| *of != Whose::User).collect(),
            pack,
            shared,
            had: Default::default(),
            named: Default::default(),
            files: OnceLock::new(),
            hidden: Default::default(),
            have_two: Default::default(),
            codes: modules.iter().map(|_| OnceLock::new()).collect(),
            places: OnceLock::new(),
            library,
            objects: Default::default(),
            exports: Default::default(),
            names: Default::default(),
            kept: Default::default(),
            has_leans: Default::default(),
            codes_found: OnceLock::new(),
        }
    }

    /// spec 012 FR8: whether the function `f` is one of Lean's own library here, and the file has it. (Asked for each parser of the import, and nearly always for the same few functions:
    /// so their codes, which all files of a build share, aren't taken hold of each time.)
    fn has_leans(&self, f: FnId) -> bool {
        let known = &self.imports().has_leans;
        let is = known.read().unwrap().get(&f).copied();
        is.unwrap_or_else(|| {
            let is = interp::given(self, f).is_some_and(|code| code.is_leans());
            known.write().unwrap().insert(f, is);
            is
        })
    }

    /// spec 015 FR36: the codes of the imported module at `m`, which this file shares with all that have the same of it
    /// ([`codes_of`]). `None` where the module's objects aren't persistent, as another object can have their addresses
    /// later. (What the runs of a process ask, spec 043 FR34, lacks nothing by that: a run is told of the function that it was given, not of what's
    /// looked up for its code, and what's asked of the modules' files counts for all runs, [`LeanEnv::on_disk`].)
    fn codes_in(&self, m: usize) -> Option<&ModuleCodes> {
        use lean_types::lean::environment::EnvironmentHeaderApi as _;
        use slean_lean::compiler_ir::compiler::ir::compiler_m::imported_ir_entries;
        let imports = self.imports();
        let codes = imports.codes[m].get_or_init(|| {
            let header = slean_lean::env::environment::header(self.env());
            let (data, ir) = (header.module_data(), imported_ir_entries(self.env()));
            let (data, ir) = (data.get(m)?, ir.get(m)?);
            let at = |o: &LObj| is_persistent(o).then(|| o.addr());
            // (an array of no declarations made by the import)
            let none = || ir.is_empty().then_some(0);
            Some(codes_of(HasOf {
                data: at(data.as_obj())?,
                ir: at(ir.as_obj()).or_else(none)?,
                world: imports.worlds[m],
                leans: imports.leans[m],
            }))
        });
        codes.as_deref()
    }

    /// spec 015 FR74: whose the modules are that this environment imports, and the
    /// pack the library was read from (its path and which it is).
    fn whose_modules(&self) -> (Vec<Whose>, Option<(Arc<std::path::Path>, PackKey)>) {
        use slean_lean::compiler_ir::compiler::ir::compiler_m;
        let (whose, prelude) =
            slean_lean::compiler_ir::compiler::init_attr::whose_modules(self.env());
        let source = prelude.and_then(|i| {
            let ir = compiler_m::imported_ir_entries(self.env());
            slean_lean::env::pack_read::deferred_source(ir.get(i)?)
        });
        (whose, source)
    }

    /// [`Imports::only_code`].
    fn modules_by_code_alone(&self) -> Vec<bool> {
        use lean_types::lean::environment::{EffectiveImportApi as _, EnvironmentHeaderApi as _};
        let header = slean_lean::env::environment::header(self.env());
        header.modules().iter().map(|m| !m.has_data()).collect()
    }

    /// spec 015 FR73: the modules this environment imports, each in the version it reads
    /// ([`seen_versions`]).
    fn seen_modules(&self) -> Vec<SeenModule> {
        use lean_types::lean::environment::EnvironmentHeaderApi as _;
        let env = self.env();
        let header = slean_lean::env::environment::header(env);
        let names = slean_lean::env::environment::module_names(env);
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
                also: Vec::new(),
                library: 0,
                shown: shows && slean_lean::env::module_data::is_a_tool_s(name),
            })
            .collect();
        for t in slean_lean::env::environment::names_taken(env).iter() {
            let name = intern(&t.name.clone().into());
            let (by, of) = (t.by as usize, t.module as usize);
            if by < modules.len() && of < modules.len() {
                modules[of].taken.push(slean_ir::code::Taken { name, by });
                modules[by]
                    .also
                    .push(slean_ir::code::Taken { name, by: of });
            }
        }
        modules
    }

    /// spec 015 FR74: whether the imported module `m` is Lean's own library's.
    fn is_leans(&self, m: &ImportedModule) -> bool {
        self.imports().leans[m.idx as usize]
    }

    /// The index of the imported module `m`.
    fn place(&self, m: FnId) -> Option<u32> {
        let names = slean_lean::env::environment::module_names;
        let places = self.imports().places.get_or_init(|| {
            let names = names(self.env());
            let ids = names.iter().map(|n| name_id(n.as_obj()));
            ids.zip(0..).collect()
        });
        places.get(&m).copied()
    }

    /// spec 015 FR78: the function that the code of the imported module `m` means by the name `f`, which it calls or
    /// partially applies (`closed_over`): `f` alone, unless several modules have a function of that name. Then it's
    /// the one that the module can mean ([`meant`]), or no function where nothing says which.
    fn meant_by(&self, m: u32, f: &Name, closed_over: bool) -> Name {
        let shared = |f: &Name| self.imports().shared.contains_key(&intern(f));
        let boxed = closed_over && f.last_str() == Some("_boxed");
        if f.owner().is_some() || !shared(f) && !(boxed && shared(&f.prefix())) {
            return f.clone();
        }
        self.told(m, f, meant(self, m, f, closed_over))
    }

    /// The function that the source of the imported module `m` names as `f`, in an `[init]` attribute
    /// ([`meant::written`]).
    fn written_by(&self, m: u32, f: &Name) -> Name {
        self.told(m, f, meant::written(self, m, f))
    }

    /// The function `f` that the module `m` means, where `meant` says which, or no function.
    fn told(&self, m: u32, f: &Name, meant: Result<Meant<u32>, String>) -> Name {
        match meant {
            Ok(Meant::One(of)) => self.function_of(of, f),
            Ok(Meant::Nobody) => f.clone(),
            Ok(Meant::Several(_)) | Err(_) => f.of(Owner::Unclear(self.name_at(m))),
        }
    }

    /// spec 015 FR92: the two functions `f` that the modules `among` have, one that is declared and one that Lean's compiler
    /// made.
    fn two_among(&self, f: &Name, among: &[u32]) -> Option<slean_base::compilers_names::Two> {
        let among: Vec<usize> = among.iter().map(|m| *m as usize).collect();
        let f = name_obj(intern(&f.plain()));
        asked::by_code(|| two_of_a_name::among(self.env(), &f, &among, Which::Loaded))
    }

    /// spec 015 FR92: whether the module `m` has two functions `f` ([`LeanEnv::two_among`]). Asked of each function that runs,
    /// and next to no module has two of any name: that's asked once.
    fn has_two_of(&self, m: &ImportedModule, f: &Name) -> bool {
        self.names_one_twice(m.idx as usize) && self.two_among(f, &[m.idx as u32]).is_some()
    }

    /// Whether the module `m` has a name twice.
    fn names_one_twice(&self, m: usize) -> bool {
        use slean_lean::compiler_ir::compiler::ir::compiler_m::names_one_twice;
        let ask = || names_one_twice(self.env(), m);
        // (asked before anybody waits for the answer: a file that can't be read is left from here, spec 015 FR128)
        let kept = |its: &ModuleCodes| {
            let is = its.twice.get().copied().unwrap_or_else(ask);
            *its.twice.get_or_init(|| is)
        };
        self.codes_in(m).map_or_else(ask, kept)
    }

    /// spec 015 FR92: whether the module of the function `f` has two of its name, or of its boxed version's
    /// ([`LeanEnv::two_among`]).
    fn has_two(&self, f: &Name) -> bool {
        let is_two = |f: &Name| {
            let m = self.module_with(f, None);
            m.is_some_and(|m| self.has_two_of(&m, f))
        };
        is_two(f) || f.last_str() != Some("_boxed") && is_two(&f.str("_boxed"))
    }

    /// Whether a function of a loaded library can be one of two ([`LeanEnv::has_two`]).
    fn some_have_two(&self) -> bool {
        let imports = self.imports();
        *imports.have_two.get_or_init(|| {
            let names = slean_lean::env::environment::module_names(self.env());
            let in_memory = |i: usize| {
                let library = imports.library.as_ref().zip(names.get(i));
                library.is_some_and(|(l, m)| l.has(name_of(name_id(m.as_obj()))))
            };
            let users = imports
                .leans
                .iter()
                .enumerate()
                .filter(|(_, leans)| !**leans);
            let mut users = users.map(|(i, _)| i).filter(|i| !in_memory(*i));
            users.any(|i| self.names_one_twice(i))
        })
    }

    /// The function `f` of the module `m`: by its name alone, where that gives it here.
    fn function_of(&self, m: u32, f: &Name) -> Name {
        let given = self.module_with(f, None).map(|given| given.idx as u32);
        match given == Some(m) {
            true => f.clone(),
            false => self.owned_by(m, f),
        }
    }

    /// The function `f` of the module `m`, by a name that says so.
    fn owned_by(&self, m: u32, f: &Name) -> Name {
        f.of(match self.imports().leans.get(m as usize) {
            Some(true) => Owner::Library,
            _ => Owner::Module(self.name_at(m)),
        })
    }

    /// The name of the module `m`.
    fn name_at(&self, m: u32) -> FnId {
        let names = slean_lean::env::environment::module_names(self.env());
        name_id(names.get(m as usize).expect("an imported module").as_obj())
    }

    /// Whether the module `m` is of the module system, and its imports, each with its flags `importAll`, `isExported` and
    /// `isMeta`: as the import read them, or as its files say, of one that an import of the module system hides. `None`
    /// where those aren't there.
    fn imports_of(&self, m: &Name) -> Option<(bool, Vec<(Name, [bool; 3])>)> {
        use lean_types::lean::environment::ModuleDataApi as _;
        use lean_types::lean::setup::ImportApi as _;
        let Some(data) = self.data_of(m) else {
            return self.hidden(m).map(|m| m.imports.clone());
        };
        let import = data.imports().iter().map(|i| {
            let flags = [i.import_all(), i.is_exported(), i.is_meta()];
            (name_of(name_id(i.module().as_obj())).clone(), flags)
        });
        Some((data.is_module(), import.collect()))
    }

    /// The data that the import read of the module `m`; `None` of one that it didn't.
    fn data_of(&self, m: &Name) -> Option<lean_types::lean::environment::ModuleData> {
        use lean_types::lean::environment::EnvironmentHeaderApi as _;
        let header = slean_lean::env::environment::header(self.env());
        let at = self.place(intern(m))? as usize;
        header.module_data().get(at).cloned()
    }

    /// What the files say of the module `m`, which the environment doesn't import.
    fn hidden(&self, m: &Name) -> Option<Arc<Hidden>> {
        let imports = self.imports();
        if let Some(known) = imports.hidden.read().unwrap().get(m) {
            return known.clone();
        }
        let library = imports.pack.as_ref().map(|(_, id)| *id);
        let found = self.on_disk(m).and_then(|of| {
            let leans = library.is_some() && of.pack() == library;
            let imports = of.imports().ok()?;
            Some(Arc::new(Hidden { imports, leans }))
        });
        let mut all = imports.hidden.write().unwrap();
        all.insert(m.clone(), found.clone());
        found
    }

    /// The files of the module `m`, as every reader finds them: beside the one that the import read, or on the search
    /// path, of a module that it didn't read. `None` where they aren't there any more, or not as they were read. (What
    /// somebody finds in them, the import says nothing of. It's asked where two modules have one name.)
    fn on_disk(&self, m: &Name) -> Option<OnDisk> {
        // (the code that's made by that is all runs' of the process: so nobody comes here ahead of an import, which may not need it)
        slean_rt::second_stack::gives_up_a_try();
        asked::for_all_runs();
        use slean_lean::elab::import::FilesRead;
        let read = || FilesRead::of(self.env());
        let read = self.imports().files.get_or_init(read);
        let of = match self.data_of(m) {
            Some(data) => OnDisk::beside(m, read.of_data(data.as_obj().addr())?),
            None => {
                let dirs = slean_lean::data::util::path::search_path_dirs();
                let dirs: Vec<std::path::PathBuf> = dirs.into_iter().map(Into::into).collect();
                OnDisk::find(m, &dirs)
            }
        };
        of.ok()
            .filter(|of| of.files().all(|(file, pack)| read.is_as_read(file, pack)))
    }

    /// spec 015 FR77: the code of the function `f` (or of `f._boxed`) of the imported module `m`, when the
    /// run loaded the module: the library's, run there.
    fn loaded_code(&self, m: &ImportedModule, f: &Name, boxed: bool) -> Option<Option<Arc<Code>>> {
        let library = self.imports().library.as_ref()?;
        let m = name_of(m.name);
        library.has(&m).then(|| library.code(&m, f, boxed))
    }

    /// The code of the function `f` (or of `f._boxed`) the imported module `m` declares; none where it declares two (spec 015 FR92: nothing
    /// says which, [`Env::why_missing`]). It's found once for all files that have the same of the module (FR36), but for one that the run
    /// loaded, whose library has its own.
    fn code_in(&self, m: &ImportedModule, f: FnId, boxed: bool) -> Option<Arc<Code>> {
        let find = || {
            let name = name_of(f);
            let has_two = || match boxed {
                true => self.has_two_of(m, &name.str("_boxed")),
                false => self.has_two_of(m, name),
            };
            if !self.is_leans(m) && has_two() {
                return None;
            }
            let loaded = self.loaded_code(m, name, boxed);
            loaded.unwrap_or_else(|| self.read_code(m, f, boxed))
        };
        let library = self.imports().library.as_ref();
        let is_loaded = library.is_some_and(|l| l.has(name_of(m.name)));
        let Some(its) = self.codes_in(m.idx as usize).filter(|_| !is_loaded) else {
            return find();
        };
        let known = its.codes.read().unwrap().get(&(f, boxed)).cloned();
        let code = known.unwrap_or_else(|| {
            slean_base::mem::for_the_process(|| {
                let code = find();
                let mut codes = its.codes.write().unwrap();
                codes.entry((f, boxed)).or_insert(code).clone()
            })
        });
        // (this one is the process's, whoever asks)
        let for_all = || self.imports().codes_found.get()?.current();
        if let (Some(code), Some(codes)) = (&code, for_all())
            && codes.insert((f, boxed), code.clone()).is_none()
        {
            slean_base::logln!("codes-for-all", "found for all files: {}", code.name);
        }
        code
    }

    /// The code of the function `f` (or of `f._boxed`) that the imported module `m` has, read from its declaration.
    fn read_code(&self, m: &ImportedModule, f: FnId, boxed: bool) -> Option<Arc<Code>> {
        let imports = self.imports();
        let at = m.idx as u32;
        let world = imports.worlds[at as usize];
        let each = |f: &Name, closed_over: bool| self.meant_by(at, f, closed_over);
        let names = match self.is_leans(m) {
            true => LEANS,
            false if imports.shared.is_empty() => Meaning::Of(None),
            false => Meaning::Each(&each),
        };
        let name = name_of(f);
        let known = match name.owner() {
            None if !boxed => name.clone(),
            _ if boxed => self.function_of(at, &name.plain().str("_boxed")),
            _ => self.function_of(at, &name.plain()),
        };
        // (Lean's own: a function of the process's, whatever is seen of it)
        let is_extern = || self.is_leans(m) || self.is_extern_in(at, &known);
        let code = self.pack_code(&known, m.idx, world, names, is_extern);
        code.or_else(|| {
            let d = self.find_decl_at(f, boxed, Some(m.idx))?;
            let known = Some(intern(&known));
            Some(decl_code(d.as_obj(), known, world, names, is_extern))
        })
    }

    /// The code of `f` (or of `f._boxed`): an imported declaration's, or a declaration of the current module's
    /// from this environment.
    fn find(&self, f: FnId, boxed: bool) -> Option<Arc<Code>> {
        match self.found(f, boxed) {
            Found::Imported(code) => code,
            Found::Local => self.find_decl_at(f, boxed, None).map(|d| {
                let name = name_of(f);
                match boxed {
                    true => self.own_code(d.as_obj(), &name.str("_boxed")),
                    false => self.own_code(d.as_obj(), name),
                }
            }),
        }
    }

    /// The code of the file's own function `f`, of which `d` is the declaration.
    ///
    /// spec 044 FR62: this is the one place where a function of the file's own comes to run. A run that has only its imports' code here leaves before it does.
    fn own_code(&self, d: &LObj, f: &Name) -> Arc<Code> {
        if slean_rt::session::leaves_before("code of its own") {
            interp::throw("the run of this file is over");
        }
        if asked::on() {
            gives_what_it_names(d);
        }
        let each = |f: &Name, _| self.the_files(f);
        let names = match self.imports().only_code.contains(&true) {
            true => Meaning::Each(&each),
            false => Meaning::Of(None),
        };
        decl_code(d, Some(intern(f)), HERE, names, || true)
    }

    /// Whether everything that the file declares before this environment is checked: asking for a function of
    /// the file waits for that.
    fn is_checked(&self) -> bool {
        lean_types::externs::init::system::io::get_task_state(&self.env().checked()) == 2
    }

    /// What the imports have of `f` (or of `f._boxed`): what the first lookup in an environment of the same
    /// imports found ([`Found`], spec 015 FR36).
    fn found(&self, f: FnId, boxed: bool) -> Found {
        self.known(f, boxed).unwrap_or_else(|| {
            // (whoever asks first pays no heartbeats for it, else a file's count went by who came before)
            let found = abi::without_heartbeats(|| self.finds(f, boxed));
            self.note_found([(f, boxed, found.clone())]);
            found
        })
    }

    /// [`LeanEnv::found`], if somebody has found it: before the process had sessions, or in this one.
    fn known(&self, f: FnId, boxed: bool) -> Option<Found> {
        if let Some(code) = self.found_for_all(f, boxed) {
            return Some(Found::Imported(Some(code)));
        }
        let at = self.env().base().private().header().as_obj().addr();
        FOUND_BY_IMPORTS.with(|c| c.0.read().unwrap().get(at, f, boxed))
    }

    /// The code of `f` (or of `f._boxed`), if some session of these imports has found it ([`CodesFound`]).
    fn found_for_all(&self, f: FnId, boxed: bool) -> Option<Arc<Code>> {
        let codes = self.imports().codes_found.get()?.current()?;
        codes.get(&(f, boxed))
    }

    /// [`LeanEnv::found`], looked for now.
    fn finds(&self, f: FnId, boxed: bool) -> Found {
        let name = name_of(f);
        match (self.imported_module(name), name.owner()) {
            (Some(m), _) => Found::Imported(self.code_in(&m, f, boxed)),
            (None, _) if self.is_the_files(&name) => Found::Local,
            // spec 015 FR74: a name Lean's library uses is the library's.
            (None, Some(Owner::Library)) => {
                let name = name.plain();
                Found::Imported(self.library_code(&match boxed {
                    true => name.str("_boxed"),
                    false => name,
                }))
            }
            (None, _) => Found::Imported(None),
        }
    }

    /// Whoever asks these imports for one of these functions is told this from now on.
    fn note_found(&self, these: impl IntoIterator<Item = (FnId, bool, Found)>) {
        let header = self.env().base().private().header().as_obj();
        let imports = self.imports();
        let these: Vec<_> = these
            .into_iter()
            .filter(|(f, boxed, _)| self.found_for_all(*f, *boxed).is_none())
            .collect();
        if these.is_empty() {
            return;
        }
        FOUND_BY_IMPORTS.with(|c| {
            let mut c = c.0.write().unwrap();
            for (f, boxed, found) in these {
                let hold = || (Shared::new(header.clone()), imports.clone());
                c.insert(header.addr(), hold, f, boxed, found);
            }
        });
    }

    /// spec 015 FR74: the code of the function `f` of Lean's library as the toolchain's pack has it,
    /// body included: for one this environment has the signature of, or no trace (a helper no other
    /// module sees), or whose name it gives a user's function. `None` where the library is in no
    /// pack. spec 015 FR73: in the world [`ALONE`], as the pack is read now, not by the import.
    fn library_code(&self, f: &Name) -> Option<Arc<Code>> {
        let (path, id) = self.imports().pack.as_ref()?;
        let row = decoded_pack(path, *id)?.ir_row(f);
        let row = row.unwrap_or_else(|e| interp::unreadable(e))?;
        pack_code_at(path, *id, row, f.clone(), ALONE, LEANS, || true)
    }

    /// spec 015 FR64: the code of `f` decoded from its pack row, when module `idx`
    /// (which declares `f`) has its IR entries deferred in a pack (spec 017 FR59) and they hold the
    /// declaration: no Lean `Decl` object made (building one for each lookup was a third of
    /// `lean_eval_const`'s time on a cold file). `None` otherwise.
    fn pack_code(
        &self,
        f: &Name,
        idx: u64,
        world: World,
        names: Meaning<'_>,
        is_extern: impl FnOnce() -> bool,
    ) -> Option<Arc<Code>> {
        use slean_lean::compiler_ir::compiler::ir::compiler_m::interp_decl_row;
        let row = || interp_decl_row(self.env(), &name_obj(intern(f)), &Nat::from_u64(idx));
        let (path, id, d) = asked::by_code(row)??;
        pack_code_at(&path, id, d, f.clone(), world, names, is_extern)
    }

    /// An `Option Name` query of `f`, decoded: none of a function that the environment doesn't give by its name.
    fn name_query(
        &self,
        q: fn(LeanEnvironment, LName) -> lean_types::Option<LName>,
        f: &Name,
    ) -> Option<Name> {
        let place = |f: &Name| self.imported_module(f).map(|m| m.idx);
        if f.owner().is_some() && place(f) != place(&f.plain()) {
            return None;
        }
        let ask = || q(self.env().clone(), name_obj(intern(f)));
        let its = match place(&f.plain()) {
            Some(_) => asked::by_code(ask),
            None => ask(),
        };
        its.get().map(|n| decode_name(n.as_obj()))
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

    fn waits_for(&self, f: FnId) -> bool {
        !self.is_checked() && matches!(self.found(f, false), Found::Local)
    }

    fn whose(&self, f: FnId) -> Name {
        let name = name_of(f);
        let Some(m) = self
            .module_with(name, None)
            .filter(|_| name.owner().is_none())
        else {
            return name.clone();
        };
        self.owned_by(m.idx as u32, name)
    }

    fn why_missing(&self, f: FnId) -> Option<String> {
        let name = name_of(f);
        // spec 015 FR92: one that is declared, and one that Lean's compiler made
        let two = |among: &[u32]| self.two_among(&name, among).map(|two| two.to_string());
        let Some(Owner::Unclear(by)) = name.owner() else {
            return two(&[self.module_with(&name, None)?.idx as u32]);
        };
        let (at, plain) = (self.place(by)?, name.plain());
        // (a name says nothing of whether it is called or closed over)
        let asked = [false, true].map(|closed_over| meant(self, at, &plain, closed_over));
        let several = asked.into_iter().find_map(|meant| match meant {
            Ok(Meant::Several(of)) => Some(of),
            _ => None,
        });
        let several = several.unwrap_or_default();
        let places = several.iter().filter_map(|(m, _)| self.place(intern(m)));
        two(&places.collect::<Vec<_>>())
            .or_else(|| Some(meant::why_unclear("module", name_of(by), &plain, &several)))
    }

    fn ir_body(&self, f: FnId) -> Option<Arc<Code>> {
        // spec 015 FR60: in the module that declares `f` (`g._boxed`'s is `g`'s, as
        // `findInterpDeclBoxed` looks it up)
        let name = name_of(f);
        let base = match name.last_str() {
            Some("_boxed") => &name.prefix(),
            _ => name,
        };
        // Lean's binary has the library's functions, and no other module's: a package's needs a
        // library of its own (`precompileModules`), and is an error without one.
        let m = self.imported_module(base).filter(|m| self.is_leans(m))?;
        self.library_code(name)
            .or_else(|| module_ir_body(m.name, f))
            .filter(|code| !code.is_extern)
    }

    fn symbol_stem(&self, f: &Name) -> String {
        // (one symbol for each function: this one's name is another module's here)
        if let Some(Owner::Module(_)) = f.owner() {
            return format!("{}.{}", f.mangle("l_"), intern(f));
        }
        use slean_lean::compiler_ir::compiler::mod_pkg_ext::get_symbol_stem;
        let ask = || get_symbol_stem(self.env().clone(), name_obj(intern(f)));
        let stem = match self.imported_module(f) {
            Some(_) => asked::by_code(ask),
            None => ask(),
        };
        stem.as_str().to_string()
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
        let stem = f.mangle(&slean_base::symbol::package_prefix(
            pkg.get().map(|p| p.as_str()),
        ));
        let boxed = boxed.then(|| slean_base::symbol::boxed(&stem));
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

    fn gives(&self, owner: Owner, f: &Name) -> bool {
        self.imported_module(f).is_some_and(|here| match owner {
            Owner::Library => self.is_leans(&here),
            Owner::Module(m) => here.name == m,
            Owner::Build(_) | Owner::Unclear(_) => false,
        })
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        // (another module's by this name here: its own module says it)
        if let Some(Owner::Module(m)) = f.owner() {
            use slean_lean::compiler_ir::compiler::init_attr::has_init_attr_in;
            let name = name_obj(intern(f));
            let has = |m: u32| has_init_attr_in(self.env(), &Nat::from_u64(m.into()), &name);
            return self.place(m).is_some_and(has);
        }
        self.name_query(
            slean_lean::compiler_ir::compiler::init_attr::get_init_fn_name_for_q,
            f,
        )
        .is_some()
    }

    fn module_has_native_code(&self, f: &Name) -> bool {
        // (the module being elaborated has none)
        let objects = self.module_with(f, None).map(|m| self.objects_of(&m));
        objects.is_some_and(|o| o.first.is_some() || o.set.is_some() && self.has_init_attr(f))
    }

    fn own_object(
        &self,
        f: &Name,
        world: Option<World>,
        kind: Kind,
    ) -> Option<Option<abi::Object>> {
        let module = self.module_with(f, world);
        // (Lean's own functions are slean's: spec 015 FR74)
        if module.as_ref().is_some_and(|m| self.is_leans(m)) {
            return None;
        }
        // (beside libraries in memory: what those use, spec 015 FR77)
        let beside = self.imports().library.as_ref().zip(module.as_ref());
        if let Some(object) = beside.and_then(|(l, m)| l.object(name_of(m.name))) {
            return Some(object);
        }
        let objects = module.map(|m| self.objects_of(&m)).unwrap_or_default();
        let object = match kind.is_constant() {
            true => (objects.first).or_else(|| objects.set.filter(|_| self.has_init_attr(f))),
            false => objects.only,
        };
        // An extern's wrapper, as Lean finds it: a file may declare one of the library's again.
        let wrapped = || {
            use slean_ir::{jit::c_extern_entry, types::Callable as _};
            let d = self.signature_alone(f);
            let names_c = d.is_some_and(|d| d.ext().and_then(c_extern_entry).is_some());
            names_c && self.is_extern(f)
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
                let Some(names) = self.names_of_libraries() else {
                    return false;
                };
                let exports = self.exports();
                let none = names.clear
                    && exports.shared.is_empty()
                    && exports.maths.is_none()
                    && !self.some_have_two();
                exports.anyones.is_none()
                    && (none || !self.has_two(f) && !self.calls_another(f, &names))
            };
            o.is_program() || clear() || undefined()
        };
        Some(object.filter(its_own))
    }

    fn native_module(&self, f: &Name) -> Option<slean_ir::probe::NativeModule> {
        let module = self.imported_module(f)?;
        let (module, init_symbol) = self.module_init_symbol(&module);
        Some(slean_ir::probe::NativeModule {
            has_native: !abi::lookup_initializer(&init_symbol).is_null(),
            module: module.clone(),
            init_symbol,
        })
    }

    fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
        self.name_query(
            slean_lean::compiler_ir::compiler::init_attr::get_regular_init_fn_name_for_q,
            f,
        )
    }

    fn builds(&self) -> Option<Arc<dyn initialized::Builds>> {
        use slean_lean::compiler_ir::compiler::init_attr::ImportedCode;
        use slean_rt::containers::regions;
        let imports = self.imports();
        let mut kept = imports.kept.lock().unwrap();
        if let Some(its) = kept.as_ref().filter(|its| its.code.current().is_some()) {
            return Some(its.clone());
        }
        let users = (imports.worlds.iter().zip(&imports.leans).zip(0..))
            .filter(|((_, leans), _)| !**leans)
            .map(|((world, _), m)| (self.name_at(m), (m, *world)));
        let its = Arc::new(Users {
            modules: users.collect(),
            shared: imports.shared.keys().copied().collect(),
            code: regions::Kept::new(ImportedCode::of(self.env())),
        });
        *kept = Some(its.clone());
        Some(its)
    }

    fn sorry_dep(&self, f: &Name) -> Option<Name> {
        self.name_query(
            slean_lean::compiler_ir::compiler::ir::compiler_m::get_sorry_dep,
            f,
        )
    }

    fn time_interpretation(&self, decl: &dyn Fn() -> Option<FnId>, f: &mut dyn FnMut()) {
        // `time_task t("interpretation", opts, fn)` in `with_interpreter`: nothing to time with the
        // profiler off.
        if !slean_lean::data::util::profile::is_on(&self.opts()) {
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
        // (before anything is made here: who looks for it can leave with an error)
        let decl = decl();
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
        // The interpreter's constructor: `opts.get_bool(interpreter.prefer_native, …)`.
        static PREFER: OnceLock<FnId> = OnceLock::new();
        let prefer = name_obj(
            *PREFER.get_or_init(|| intern(&Name::from_dotted("interpreter.prefer_native"))),
        );
        slean_lean::data::data::options::get_bool_q(self.opts(), &prefer)
            .unwrap_or(slean_base::INTERPRETER_PREFERS_NATIVE)
    }

    fn closure_decl(&self, code: &Code) -> Obj {
        // spec 015 FR74: a function of Lean's library is that of its name in every environment: the
        // closure holds the name.
        if code.is_leans() {
            return into_raw(name_obj(intern(&code.name))) as Obj;
        }
        // spec 015 FR78: so is one whose name gives another module's: its closure holds the module's name and its own.
        if let Some(Owner::Module(m)) = code.name.owner() {
            let names = [name_obj(m).into_obj(), name_obj(code.id).into_obj()];
            return into_raw(LObj::new_ctor(0, names, 0).finish()) as Obj;
        }
        // spec 015 FR64: a code decoded from its pack row has no `Decl` object. Its closure holds
        // the declaration's object, built from the pack as the lookup without FR64 builds it: a
        // closure outlives the process that made it (an import base written to disk and mapped by
        // the next `lean`), where a function's number names nothing or another function (it was
        // the number: tests/pkg/rebuild's worker indexed an empty table of names).
        if code.origin == slean_ir::code::PACK_ORIGIN {
            // (spec 015 FR73: `g._boxed` is in `g`'s module, or a function of that name in another one)
            let at = |f: &Name, boxed| {
                let m = self.imported_module(f)?;
                let its = self.imports().worlds[m.idx as usize] == code.world;
                its.then(|| self.find_decl_at(intern(f), boxed, Some(m.idx)))?
            };
            let found = at(&code.name, false).or_else(|| match code.name.last_str() {
                Some("_boxed") => at(&code.name.prefix(), true),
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
        // A name has a prefix and a last component, and a pair of names no tag of a name's; a `Decl` has four fields
        // or more.
        let two = d.ctor().filter(|c| c.num_objs() == 2)?;
        Some(intern(&match two.tag() {
            0 => name_of(name_id(two.field(1))).of(Owner::Module(name_id(two.field(0)))),
            _ => name_of(name_id(d)).of(Owner::Library),
        }))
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
            return match interp::given(self, f) {
                // spec 015 FR60: a signature runs its body
                Some(code) if code.is_extern => self.ir_body(f).unwrap_or(code),
                Some(code) => code,
                None => interp::throw_unknown(f),
            };
        }
        // spec 015 FR73: an imported declaration's code is its module's here, found as any call of
        // it finds it.
        let name = name_of(name_id(decl_name_obj(d)));
        let (base, boxed) = match name.last_str() {
            Some("_boxed") => (intern(&name.prefix()), true),
            _ => (intern(name), false),
        };
        match self.found(base, boxed) {
            Found::Imported(Some(code)) => code,
            // (a library's holds names: above)
            Found::Imported(None) => {
                let is_extern = || self.is_extern(name_of(base));
                decl_code(d, None, ALONE, Meaning::Of(None), is_extern)
            }
            // (the closure's own declaration, whatever the environment has of the name by now)
            Found::Local => self.own_code(d, name),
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

    fn jit_compile(&self, code: &Code, known: &slean_ir::interp::KnownCodes<'_>) {
        // The environment of the interpreter running `code`, which the compiled code's handle
        // keeps for every thread that runs the code: its counts must be atomic, or two threads
        // updating them at once lose updates and free it early.
        slean_ir::jit::compile_hot(Arc::new(self.shared_copy()), code, known);
    }

    fn is_fixed(&self, code: &Code, most: u64) -> Option<bool> {
        // (what the file declares can be asked for once all of it is checked: [`LeanEnv::compilers_decl`])
        let says = self.is_checked() || !code.is_the_files();
        let asks = || slean_ir::fixed::is_fixed_within(&self.shared_copy(), code, most);
        says.then(asks).flatten()
    }

    fn extern_boxed(&self, code: &Code) -> Option<usize> {
        // The wrapper calls the extern's C function only: the copy is the compiler's.
        slean_ir::jit::compile_extern_boxed(Arc::new(self.shared_copy()), code)
    }

    fn stock_links(&self, f: &Name) -> bool {
        // (by the module's place: a package may have a `Std.Extra`)
        self.gives(Owner::Library, f)
    }

    fn is_look(&self, f: &Name) -> bool {
        // (asked of code that runs: it waits for no proof)
        let is_declared = |f: &Name| {
            let f = name_obj(intern(f));
            slean_lean::env::environment::contains_on_branch_unrecorded(self.env(), &f)
        };
        slean_ir::numbers::is_look(f, |g| self.stock_links(g), is_declared)
    }

    // (an `Arc` because `Env` has it: the environments that threads share are others)
    #[allow(clippy::arc_with_non_send_sync)]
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
    /// What `of` makes of the IR declaration that the compiler is given for `f`, if any, as its module has it: of its object, whether that module is Lean's own, and whether it's an `@[extern]`.
    fn compilers_decl<R>(
        &self,
        f: &Name,
        of: impl FnOnce(&LObj, bool, &dyn Fn() -> bool) -> Option<R>,
    ) -> Option<R> {
        // spec 015 FR10: the declarations of the module being elaborated are read from its
        // kernel-checked environment, which the running code may itself be producing (a
        // tactic's code, say): the compiler waits for none of them, leaving such a function to
        // the interpreter until that environment is ready.
        if self.imported_module(f).is_none() && !self.is_checked() {
            return None;
        }
        if let Some(d) = self.find_decl(intern(f), false) {
            let leans = self.gives(Owner::Library, f);
            return of(d.as_obj(), leans, &|| self.is_extern(f));
        }
        // (the boxed version of a function, which has no name of its own among the imports)
        let m = self.module_with(f, None)?;
        let d = self.find_decl_at(intern(f), false, Some(m.idx))?;
        let is_extern = || self.is_extern_in(m.idx as u32, &f.plain());
        of(d.as_obj(), self.is_leans(&m), &is_extern)
    }
}

impl slean_ir::jit::JitEnv for LeanEnv<SharedObjs> {
    fn body(&self, f: &Name) -> Option<Arc<slean_ir::types::Decl>> {
        // spec 015 FR77: a loaded library's function is compiled there, and called from here.
        let of = self.imported_module(f);
        let at = of
            .as_ref()
            .filter(|m| !self.is_leans(m))
            .map(|m| m.idx as u32);
        if of.and_then(|m| self.loaded_code(&m, f, false)).is_some() {
            return None;
        }
        // spec 015 FR73, FR78: with the functions that it means in the place of their names, as the interpreter runs it.
        let each = |n: &Name, closed_over: bool| match at {
            Some(m) => self.meant_by(m, n, closed_over),
            None if self.imported_module(f).is_none() => self.the_files(n),
            None => n.clone(),
        };
        let d = self.compilers_decl(f, |d, leans, is_extern| decoded_decl(d, leans, is_extern))?;
        let slean_ir::types::Decl::Fdecl { body, .. } = &*d else {
            return Some(d);
        };
        if f.owner().is_none() && body.all_callees(&|n, closed_over| each(n, closed_over) == *n) {
            return Some(d);
        }
        let mut d = slean_ir::types::Decl::clone(&d);
        d.rename(f.clone());
        d.map_callees(&each);
        Some(Arc::new(d))
    }

    fn signature(&self, f: &Name) -> Option<slean_ir::types::Signature> {
        let d = self.compilers_decl(f, |d, _, is_extern| signature_of(d, is_extern))?;
        let linked = |d: &slean_ir::types::Decl| self.stock_links(d.name());
        Some(slean_ir::types::Signature::new(d, linked))
    }

    fn id(&self, f: &Name) -> FnId {
        let leans = f.owner().is_none() && self.gives(Owner::Library, f);
        intern(&f.used_by(leans.then_some(Owner::Library)))
    }

    fn compiles(&self, d: &slean_ir::types::Decl) -> bool {
        let slean_ir::types::Decl::Fdecl { name, body, .. } = d else {
            return true;
        };
        let mut used = Vec::new();
        body.callees(&mut used);
        // (nor is a loaded library's: it is compiled in the library)
        let Some(m) = self.imported_module(name) else {
            return true;
        };
        match self.is_leans(&m) {
            true => used.iter().all(|f| self.gives(Owner::Library, f)),
            // spec 015 FR73: an imported function's code is that of every environment importing its
            // module in the same version, whatever the module being elaborated declares.
            false => used.iter().all(|f| self.module_with(f, None).is_some()),
        }
    }
}

/// The IR declaration of a `Decl` object, decoded, as stock Lean runs it, whose own library's `leans` says that it is. It's whoever asks for it that has it, and nobody else: a function's body is asked for once to
/// see what it names, which is noted, and once or twice to compile it.
/// `is_extern`: whether it's an `@[extern]`, or what is seen of a definition ([`slean_ir::types::Decl::as_no_extern`]).
fn decoded_decl(
    d: &LObj,
    leans: bool,
    is_extern: impl FnOnce() -> bool,
) -> Option<Arc<slean_ir::types::Decl>> {
    let decl = Decoder::new().decl(LiveObj(raw(d)), None).ok()?;
    let decl = as_attributes_say(decl, is_extern);
    Some(Arc::new(slean_ir::packobj::as_run(decl, leans)))
}

/// The same without its body, kept for a persistent, imported object until regions are released ([`ByAddr`]): code that's compiled asks for that of each function that it calls, and of most again and again.
/// `is_extern` is asked once of an object that's kept, so every caller has to ask the attribute.
fn signature_of(d: &LObj, is_extern: impl FnOnce() -> bool) -> Option<Arc<slean_ir::types::Decl>> {
    static CACHE: OnceLock<RwLock<ByAddr<Arc<slean_ir::types::Decl>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    let persistent = is_persistent(d);
    if persistent && let Some(x) = cache.read().unwrap().get(d.addr()) {
        return Some(x.clone());
    }
    let read = || {
        let decl = Decoder::new().without_body(LiveObj(raw(d)), None).ok()?;
        Some(Arc::new(as_attributes_say(decl, is_extern)))
    };
    if !persistent {
        return read();
    }
    slean_base::mem::for_the_process(|| {
        let decl = read()?;
        cache.write().unwrap().insert(d.addr(), decl.clone());
        Some(decl)
    })
}

/// `decl`, or what is seen of a definition where it has the form of an extern's and isn't one.
fn as_attributes_say(
    decl: slean_ir::types::Decl,
    is_extern: impl FnOnce() -> bool,
) -> slean_ir::types::Decl {
    match matches!(decl, slean_ir::types::Decl::Extern { .. }) && !is_extern() {
        true => decl.as_no_extern(),
        false => decl,
    }
}

#[allow(clippy::arc_with_non_send_sync)] // (as [`Env::owned`])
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
/// that slean-ir never depends on the Lean crate (slean-frontend's `set_up` calls this before any Lean code
/// runs): the setup a stub closure over one of Lean's
/// environments runs first when no entry point did yet (spec 015 FR28).
pub fn install() {
    abi::give_the_runtime(runtime::RUNTIME);
    interp::set_lean_env_factory_init(init);
    // spec 010 FR24: an idle worker releases its cached interpreter and the environment it holds
    slean_rt::task::on_worker_idle(slean_ir::interp::release_thread_interpreter);
    // spec 043 FR20, spec 017 FR59: the code this process interprets and compiles tells of the fields of
    // the environment it reads itself: of all that matter once the process records what commands
    // read. Native code tells nothing: what an import left to be built is built before any runs.
    use slean_lean::env::raw_fields;
    watch_fields(raw_fields::For::All);
    raw_fields::set_watch_recording(|| watch_fields(raw_fields::For::Recording));
    raw_fields::set_watch_asked(|| watch_fields(raw_fields::For::Asked));
    // (a module's `lean` that Lake has started, or one that keeps its commands, or that somebody asks for it; Lake's own process and its workers say so themselves)
    if slean_base::env::SLEAN_INTERNAL_MADE_AT.is_set()
        || slean_base::env::SLEAN_INTERNAL_COMMANDS.is_set()
        || slean_base::env::debug("asked")
    {
        raw_fields::watch_asked();
    }
    slean_base::natives::before_foreign_code(|| {
        slean_lean::env::pack_read::build_all();
        lean_obj::later::make_all();
    });
    slean_reuse::cells::ask_the_initializers_by(|| {
        let all = initialized::values().into_iter();
        let value = |at: usize| {
            let p = at as RawLean;
            // SAFETY: a constant's value, which lives as long as the session or the process.
            unsafe { lean_obj::ffi::borrow::<LObj>(&p) }.clone()
        };
        all.map(|(at, name)| (value(at), (*name).clone())).collect()
    });
    slean_lean::compiler::lcnf::names_here::ask_the_files_by(|env, opts, m, of| {
        // SAFETY: borrowed objects, which outlive the environment.
        let env = unsafe { LeanEnv::new(raw(env), raw(opts)) };
        let name = |m: usize| name_of(env.name_at(m as u32));
        let had = env.had_by(&name(m));
        had.is_ok_and(|had| had.is_known_to_have(&name(of)))
    });
    parsers::are_kept_by(place_of_its_parser);
    slean_lean::env::parallel_import::code_is_read_by(ahead::begin);
    // spec 015 FR90: evaluations run on a stack of their own, which an error in a user's function that
    // compiled code called leaves for good; what the calls on it changed for their extent is noted
    interp::set_evaluations(interp::Evaluations {
        evaluate: |f| slean_rt::second_stack::evaluate(f).is_some(),
        leave: slean_rt::second_stack::leave,
        gives_up_a_try: slean_rt::second_stack::gives_up_a_try,
    });
    let says = interp::deep_recursion();
    slean_rt::stack_overflow::on_deep_recursion(slean_ir::jit::users::has, &says);
    slean_rt::object::on_incomplete_case(interp::raise_incomplete_case);
    for note in [
        interp::note,
        lean_obj::states::note,
        lean_types::derive_via::note,
        slean_lean::session::note,
        slean_olean_abi::reader::note,
    ] {
        slean_base::scoped::note_with(note);
    }
    // spec 015 FR86: a closure over code compiled just in time is saved as the interpreter's own
    lean_obj::states::set_stands_for(|o| {
        // SAFETY: a live closure, as whoever asks says; the stub made is a new reference.
        let stub = unsafe { interp::stub_of_compiled(o as Obj) };
        stub.map(|s| unsafe { lean_obj::ffi::from_raw::<LObj>(s as RawLean) })
    });
    // spec 010 FR112: a thunk that a module's file has the value of may be a program's
    slean_olean_abi::live::set_catch(interp::caught);
    // spec 003 FR27: `grind`'s goals, and a stub is code of Lean's to them; and whoever looks through what a run keeps (`reuse::kept`) tells what a stub's code
    // receives from what's the interpreter's own
    lean_obj::states::set_stub_test(slean_ir::interp::context_of);
    slean_lean::grind::goal_fields::register_states();
}

/// Has slean-ir tell slean-lean's `raw_fields` of the reads of its fields: those that `whom` is told of. Code compiled
/// before that reads such a field tells nothing: the process then counts as one with foreign code.
fn watch_fields(whom: slean_lean::env::raw_fields::For) {
    use slean_ir::field_reads::{Watched, header, is_told_whole, read_whole, watch};
    use slean_lean::env::raw_fields::{For, before_read, tells_of_moves, watched};
    let told = |number: u32, o: Obj, value: Obj| {
        let (p, value) = (o as RawLean, value as RawLean);
        // SAFETY: a live object, borrowed for the call, or null (`field_reads`).
        let o = (!p.is_null()).then(|| unsafe { lean_obj::ffi::borrow::<LObj>(&p) });
        // SAFETY: what its field holds, which lives for the call.
        let value = unsafe { lean_obj::ffi::borrow::<LObj>(&value) };
        before_read(number, o, value);
    };
    let reads: Vec<_> = watched(whom)
        .map(|(number, field, s, known_by)| Watched {
            field,
            header: header(s.constructor, s.objects, s.scalars),
            known_by,
            number,
            moves: tells_of_moves(number),
            // (what only commands are told of: a term that they share has its place in the file with it)
            whole: whom != For::Recording,
        })
        .collect();
    if !watch(&reads, told) {
        slean_base::natives::note_foreign_code();
    }
    if whom == For::Recording {
        let made = || slean_rt::observe::reads(slean_rt::observe::Reads::Line);
        slean_ir::places::watch(slean_rt::observe::place_moves, made);
        fn of(o: Obj, asks: impl Fn(&LObj) -> bool) -> bool {
            let p = o as RawLean;
            // SAFETY: a live object, borrowed for the call (`slean_ir::numbers`).
            asks(unsafe { lean_obj::ffi::borrow::<LObj>(&p) })
        }
        let asks = slean_ir::numbers::Asks {
            has_number: |o, first| of(o, |o| lean_obj::numbers::has_number(o, first)),
            is_a_key: |o, first| of(o, |o| lean_obj::numbers::is_a_key(o, first)),
            is_auxiliary: |o| of(o, lean_obj::numbers::is_auxiliary),
            begins_names: |p| {
                let p = p as RawLean;
                // SAFETY: as above.
                lean_obj::numbers::begins_names(unsafe { lean_obj::ffi::borrow::<LObj>(&p) })
            },
        };
        if !slean_ir::numbers::watch(asks) {
            slean_base::natives::note_foreign_code();
        }
    }
    if whom == For::Asked {
        // SAFETY: what both ask of an object is what they are promised of it.
        unsafe {
            slean_rt::observe::set_whole(slean_rt::observe::Whole {
                is_told: |o| is_told_whole(o as Obj),
                read: |o| read_whole(o as Obj),
            });
        }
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

/// spec 033 FR2: finds what the modules that `env` imports are ([`Imports`]), before the process has sessions, for all of them; and has them share what they find
/// of these modules' functions (spec 015 FR36), with what was found till now. Returns `()`.
///
/// # Safety
/// Called with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_ir_know_imports(env: Obj, opts: Obj) -> Obj {
    init();
    // SAFETY: the caller's contract.
    let env = unsafe { LeanEnv::new(env, opts) };
    env.imports();
    // (a region that somebody frees meanwhile counts)
    let since = slean_base::regions::generation();
    // (all that the process has by now: what an initializer registered, a linter say, runs in the environment in which it was made, and that has a header of
    // its own, from before the module had its name)
    FOUND_BY_IMPORTS.with(|c| {
        c.0.write().unwrap().hand_over(|(_, imports), found| {
            let codes = Box::new(CodesFound::new());
            // order: each code has its own place
            for ((f, boxed), its) in found {
                if let Found::Imported(Some(code)) = its {
                    codes.insert((f, boxed), code);
                }
            }
            let codes = slean_rt::containers::regions::Kept::since(since, codes);
            let _ = imports.codes_found.set(codes);
        })
    });
    abi::lean_box(0)
}

/// spec 044 FR18: whether evaluating each of the declarations `names` (an `Array Name`) gives every environment that has the modules of `env` the same
/// ([`slean_ir::fixed::is_everyones`]).
///
/// # Safety
/// Called with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_ir_are_everyones(env: Obj, opts: Obj, names: Obj) -> u8 {
    init();
    // SAFETY: the caller's contract.
    let (env, names) = unsafe {
        let names = names as RawLean;
        let names = lean_obj::ffi::borrow::<lean_obj::LArray<LName>>(&names).clone();
        (LeanEnv::new(env, opts).shared_copy(), names)
    };
    let is_everyones = |n: &LName| {
        let f = env.the_files(name_of(name_id(n.as_obj())));
        let code = interp::given(&env, intern(&f));
        let is = code.is_some_and(|code| slean_ir::fixed::is_everyones(&env, &code));
        if !is {
            let f = f.display_cpp();
            slean_base::logln!("env-loader", "not the same for everyone: {f}");
        }
        is
    };
    // (spec 043 FR34: a run says that it was given them where it evaluates them; what's looked up for their code is nobody's question, [`LeanEnv::codes_in`])
    abi::without_heartbeats(|| names.iter().all(is_everyones)).into()
}

/// spec 012 FR8: where the parser that the constant `c` describes is kept for `env` and for every other file in which the constant has the same value: each has the same of its module, and
/// all that this names of others is Lean's own in each. `None` where it can be another value, or nothing says which `c` is meant, or another file is finding that out. The run is given `c`,
/// as by [`lean_eval_const`].
fn place_of_its_parser(
    env: &LeanEnvironment,
    opts: &Options,
    c: &LName,
) -> Option<Arc<parsers::Place>> {
    if two_of_a_name::imported(env, c).is_some() {
        return None;
    }
    // SAFETY: borrowed objects, which outlive the environment.
    let env = unsafe { LeanEnv::new(raw(env), raw(opts)) };
    let f = env.the_files(name_of(name_id(c.as_obj())));
    is_given(&f);
    // (what a library has that the run loaded is that run's own: [`LeanEnv::code_in`])
    if env.imports().library.is_some() {
        return None;
    }
    let all = &env.codes_in(env.imported_module(&f)?.idx as usize)?.parsers;
    let id = intern(&f);
    let known = all.read().unwrap().get(&id).cloned();
    let new = || all.write().unwrap().entry(id).or_default().clone();
    let its = known.unwrap_or_else(|| slean_base::mem::for_the_process(new));
    abi::without_heartbeats(|| {
        let named = || {
            let code = interp::given(&env, id)?;
            let others = slean_ir::fixed::others_named(&env.shared_copy(), &code)?;
            Some(others.iter().map(intern).collect())
        };
        // (each file is asked: one that has only the types of a module of Lean's has none of its private functions)
        let others = its.known(&its.others, named)?.as_ref()?;
        if !others.iter().all(|f| env.has_leans(*f)) {
            return None;
        }
        let is = |code: Arc<Code>| slean_ir::fixed::is_everyones(&env.shared_copy(), &code);
        let is = || interp::given(&env, id).is_some_and(is);
        let is = *its.known(&its.is_everyones, is)?;
        is.then(|| its.place.clone())
    })
}

/// The function that the file of the environment `env` means where it asks for the one called `f` ([`LeanEnv::the_files`]).
///
/// # Safety
/// `env` and `opts` are valid borrowed objects.
unsafe fn asked_for(env: Obj, opts: Obj, f: FnId) -> FnId {
    // SAFETY: the caller's contract.
    let env = unsafe { LeanEnv::new(env, opts) };
    let f = env.the_files(name_of(f));
    is_given(&f);
    intern(&f)
}

/// spec 043 FR34: the run is given the function `f` by its name.
fn is_given(f: &Name) {
    if asked::on() {
        asked::code_of(f.lean_hash());
    }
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
        // spec 015 FR92: a name of two imported functions is neither's here
        let name = lean_obj::ffi::borrow::<LName>(&cp);
        let f = catch(|| {
            let two = two_of_a_name::imported(lean_obj::ffi::borrow(&(env as RawLean)), name);
            two.map_or_else(
                || Ok(asked_for(env, opts, name_id(c))),
                |two| Err(interp::fail(two.to_string())),
            )
        });
        let r =
            f.and_then(|f| with_lean_env(env, opts, f, |i| i.catch(|| run_boxed(i, f, &mut []))));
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

/// `interpreter::run_main`, with `main`'s arguments as Lean's `List String` (borrowed); `f` is `main`.
///
/// # Safety
/// `args` is a valid `List String`.
unsafe fn run_main(i: &Interp, f: FnId, args: Obj) -> interp::IResult<u32> {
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
/// printed the same way and `runMain` returns 1. A stack overflow's ends the process where it is (spec 010 FR103).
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
        let main = catch(|| Ok(asked_for(env, opts, intern(&Name::from_dotted("main")))));
        let r =
            main.and_then(|f| with_lean_env(env, opts, f, |i| i.catch(|| run_main(i, f, args))));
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
                let mean = |n| asked_for(env, opts, name_id(n));
                match catch(|| Ok((mean(d), mean(i)))) {
                    Ok((decl, init_decl)) => with_lean_env(env, opts, decl, |i| {
                        interp::run_init(i, decl, init_decl, &HOOKS)
                    }),
                    Err(msg) => abi::lean_io_result_mk_error(abi::lean_mk_io_user_error(
                        abi::mk_string(&msg),
                    )),
                }
            }
        }
    };
}

lean_run_init!(_world: Obj);

/// spec 015 FR78: runs the `[init]` declaration `decl` of the imported module `module`: `init_decl`, whose result is its
/// value (`runInit`), or `decl` itself where that is anonymous. Both are what the module means by the name, whatever
/// another module declares under it. Returns an `IO Unit` result.
///
/// # Safety
/// Called with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_run_init_of(
    env: Obj,
    opts: Obj,
    module: u32,
    decl: Obj,
    init_decl: Obj,
) -> Obj {
    let name = |n: &Obj| {
        let n = *n as RawLean;
        // SAFETY: a valid borrowed `Name` (the caller's contract).
        name_of(name_id(unsafe { lean_obj::ffi::borrow::<LObj>(&n) }))
    };
    let mean = || {
        // SAFETY: valid borrowed objects, which outlive it (the caller's contract).
        let env = unsafe { LeanEnv::new(env, opts) };
        let init = Some(name(&init_decl)).filter(|n| !n.is_anonymous());
        let decl = env.function_of(module, &name(&decl));
        let init = init.map(|n| env.written_by(module, &n));
        init.iter().chain([&decl]).for_each(is_given);
        Ok((intern(&decl), init.map(|n| intern(&n))))
    };
    match catch(mean) {
        Ok((decl, init)) => with_lean_env(env, opts, decl, |i| match init {
            Some(init) => interp::run_init(i, decl, init, &HOOKS),
            None => interp::run_action(i, decl),
        }),
        // SAFETY: building an IO error.
        Err(msg) => unsafe {
            abi::lean_io_result_mk_error(abi::lean_mk_io_user_error(abi::mk_string(&msg)))
        },
    }
}

/// What [`interp::run_init`] asks.
const HOOKS: interp::InitHooks<'static> = interp::InitHooks {
    did: &slean_rt::init_watch::did,
    said: &io_error_text,
};

/// What the `IO.Error` `e` (borrowed) says.
fn io_error_text(e: Obj) -> String {
    let e = e as RawLean;
    // SAFETY: an error that the caller holds.
    let e = unsafe { lean_obj::ffi::borrow::<LObj>(&e) }.clone();
    slean_init::system::init::system::io_error::to_string(Value::from_obj(e))
        .as_str()
        .to_string()
}

/// spec 015 FR101: whether the initializer that the imported module `module` has for its `[init]` constant `decl` (`Name`),
/// or one that does the same, ran where this session's do: 1; 0 where it is to run. Else it can't, after what the one of an
/// earlier build did, and a new process has to import the module. 2: others changed what it made (wrote into a reference,
/// say), which a new one would lack. 3: it changed what they made, which would have it twice. 4: that one did the same as
/// this, and what it registered was replaced since.
///
/// # Safety
/// Called with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_init_ran(env: Obj, opts: Obj, module: u32, decl: Obj) -> u8 {
    use initialized::InitRan;
    let n = decl as RawLean;
    // SAFETY: a valid borrowed `Name`, and objects that outlive it (the caller's contract).
    let (decl, env_of) = unsafe {
        let decl = name_of(name_id(lean_obj::ffi::borrow::<LObj>(&n)));
        (decl, LeanEnv::new(env, opts))
    };
    let decl = env_of.function_of(module, &decl);
    if asked::on() {
        // (one of an earlier run did the same by the same code)
        use slean_lean::compiler_ir::compiler::init_attr::get_init_fn_name_for_q;
        let init = env_of.name_query(get_init_fn_name_for_q, &decl);
        init.iter().chain([&decl]).for_each(is_given);
    }
    let decl = intern(&decl);
    // (asked for each constant of a later import, where it nearly always ran: no interpreter for that)
    let ran = catch(|| {
        let code = env_of.code(decl);
        Ok(code.map(|code| initialized::has_run(&env_of, &code)))
    });
    let ran = match ran {
        Ok(Some(InitRan::Its)) => InitRan::Its,
        _ => with_lean_env(env, opts, decl, |i| interp::init_ran(i, decl)),
    };
    match ran {
        InitRan::Its => 1,
        InitRan::Replaced => 4,
        InitRan::Not(did) if slean_rt::init_watch::written_by_others(did.number) => 2,
        InitRan::Not(did) if did.wrote => 3,
        InitRan::Not(_) => 0,
    }
}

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
    asked::everything("a library that the run loaded");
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

/// spec 023 FR120: the modules (`Array Name`) that the run-time initializer of the file that's compiled in `env` initializes beside its imports
/// without `meta` ([`slean_ir::late_modules`]). `uses` (`Array (Name × Array Name)`): its functions and constants, each with what its code
/// calls and closes over.
///
/// # Safety
/// Called with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_late_modules(env: Obj, opts: Obj, uses: Obj) -> Obj {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    use lean_types::lean::setup::ImportApi as _;
    use slean_ir::late_modules;
    init();
    let uses = uses as RawLean;
    // SAFETY: valid borrowed objects, which outlive it, one of them an array of such pairs (the caller's contract).
    let (env, uses) = unsafe {
        let uses = lean_obj::ffi::borrow::<LArray<lean_types::Prod<LName, LArray<LName>>>>(&uses);
        (LeanEnv::new(env, opts), uses)
    };
    // (Every module that's compiled asks for all that its code names, once, and few of these are ever a function that this process runs. Code names most of them many times, by one object.)
    let known = std::cell::RefCell::new(FxMap::<usize, Name>::default());
    let name = |n: &LName| {
        let mut known = known.borrow_mut();
        let its = known.entry(n.as_obj().addr());
        its.or_insert_with(|| name_for_now(n.as_obj())).clone()
    };
    let header = slean_lean::env::environment::header(env.env());
    let plain = header.imports().iter().filter(|i| !i.is_meta());
    let plain = plain.map(|i| name_id(i.module().as_obj()));
    if asked::on() {
        let named = uses.iter().flat_map(|d| d.snd().iter());
        named.for_each(|f| asked::code_of(slean_rt::containers::name::hash_of(f.as_obj())));
    }
    let uses = uses.iter();
    let own = late_modules::Own {
        uses: uses
            .map(|d| (name(d.fst()), d.snd().iter().map(name).collect()))
            .collect(),
        is_meta: &|f| late_modules::Imports::is_meta(&env, f),
        is_declared: &|f| late_modules::Imports::is_declared(&env, f),
    };
    let late = late_modules::read_unset(&env, plain, &own);
    let late = late.iter().map(|m| name_obj(intern(m)));
    into_raw(LArray::from_vec(late.collect()).into_obj()) as Obj
}

impl<O: Objects> slean_ir::late_modules::Imports for LeanEnv<O> {
    fn of(&self, m: FnId, look: bool, each: &mut dyn FnMut(Listed)) -> bool {
        let place = self.place(m);
        let listed = place.and_then(|at| self.imports().listed[at as usize].as_ref());
        if let Some(listed) = listed {
            listed.iter().copied().for_each(each);
            return true;
        }
        let is_here = look || place.is_some();
        let its = is_here.then(|| self.imports_of(name_of(m))).flatten();
        for (m, [_, _, meta]) in its.iter().flat_map(|(_, imports)| imports) {
            let (module, meta) = (intern(m), *meta);
            each(Listed { module, meta });
        }
        its.is_some()
    }
    fn module_of(&self, f: &Name) -> Option<FnId> {
        let its = match f.owner() {
            None => self.module_with_name(&name_obj_for_now(f)),
            Some(_) => self.imported_module(f),
        };
        its.map(|m| m.name)
    }
    fn decl(&self, f: &Name) -> Option<Arc<slean_ir::types::Decl>> {
        self.decoded(f)
    }
    fn is_set(&self, c: &Name) -> bool {
        self.has_init_attr(c)
    }
    fn is_closed_term(&self, f: &Name) -> bool {
        // (a constant that somebody declares under such a name is none)
        slean_ir::jit::aot::named_as_closed_term(f)
            && self.checked_constant(&name_obj_for_now(f)).is_none()
    }
    fn is_leans(&self, f: &Name) -> bool {
        self.stock_links(f)
    }
    fn is_meta(&self, f: &Name) -> bool {
        let f = name_obj_for_now(f);
        slean_lean::compiler_ir::compiler::meta_attr::is_marked_meta(self.env().clone(), f)
    }
    fn is_declared(&self, f: &Name) -> bool {
        self.checked_constant(&name_obj_for_now(f)).is_some()
    }
}

/// `runModInitCore (sym : @& String) : IO Bool`: runs the native initializer `sym` if this
/// process has it.
///
/// # Safety
/// Called by Lean's compiled code with a valid borrowed string.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_run_mod_init_core(sym: Obj) -> Obj {
    // SAFETY: the function's contract.
    unsafe { run_mod_init(sym, &|_| 1) }
}

/// [`lean_run_mod_init_core`] for an import of slean's: 0 if there's none, 2 if it's slean's own (of a module of Lean's library,
/// which a program initializes once), 1 if another one's.
///
/// # Safety
/// Called with a valid borrowed string.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_run_mod_init(sym: Obj) -> Obj {
    // SAFETY: the function's contract.
    unsafe { run_mod_init(sym, &|p| 1 + usize::from(abi::is_own(p))) }
}

/// Runs the native initializer `sym` if this process has it: 0 if not, else what `which` says of its address.
///
/// # Safety
/// `sym` is a valid borrowed string.
unsafe fn run_mod_init(sym: Obj, which: &dyn Fn(*const std::ffi::c_void) -> usize) -> Obj {
    // SAFETY: a valid borrowed string (Lean's C++ entry point's signature); the symbol is a
    // module initializer `lean_object *(uint8_t)` returning an owned IO result.
    unsafe {
        init();
        let sp = sym as RawLean;
        // (no compiled module's symbol is one that is no text)
        let name = std::str::from_utf8(lean_obj::ffi::borrow::<LString>(&sp).as_bytes());
        let p = name.map_or(std::ptr::null_mut(), abi::lookup_initializer);
        // (a module without one runs `runInitAttrForMod`'s interpreted path)
        if p.is_null() {
            return abi::lean_io_result_mk_ok(abi::lean_box(0));
        }
        let f =
            std::mem::transmute::<*mut std::ffi::c_void, unsafe extern "C-unwind" fn(u8) -> Obj>(p);
        let r = f(0);
        if abi::lean_io_result_is_ok(r) {
            abi::lean_dec(r);
            abi::lean_io_result_mk_ok(abi::lean_box(which(p)))
        } else {
            r
        }
    }
}

/// The addresses of the C entry points, for binaries that link Lean's C code statically: a
/// reference from code the binary uses makes the linker keep them (they replace the C++
/// definitions, which the link renames out of the way).
pub fn entry_points() -> [*const (); 15] {
    [
        lean_eval_const as *const (),
        lean_eval_main as *const (),
        lean_run_init as *const (),
        lean_run_mod_init_core as *const (),
        slean_run_mod_init as *const (),
        slean_library_load as *const (),
        slean_library_init as *const (),
        slean_run_init_of as *const (),
        slean_library_has as *const (),
        dynlib::slean_is_own_library as *const (),
        slean_init_ran as *const (),
        slean_late_modules as *const (),
        literal::slean_literal_const as *const (),
        // Called by object code only.
        slean_ir::interp::slean_ir_throw as *const (),
        slean_ir::interp::slean_ir_add_heartbeats as *const (),
    ]
}

#[cfg(test)]
mod watched_fields_tests {
    use slean_lean::env::raw_fields::For;

    /// spec 043 FR34, FR38: a process whose runs say what they ask can record what its commands read as well (`lake build` with a module
    /// that's compiled with `--incr-save`), and is told of every field then that anybody is told of. slean-ir has so many places for the
    /// structures, their headers and those that are told of as a whole, and stops the process where one is missing.
    #[test]
    fn all_that_can_be_watched_has_a_place() {
        for whom in [For::All, For::Asked, For::Recording, For::Asked] {
            super::watch_fields(whom);
        }
    }
}

#[cfg(test)]
mod seen_versions_tests {
    use super::*;
    use lean_types::lean::environment::{ModuleData, ModuleDataApi};
    use slean_base::sync::{Mutex, mpsc};
    use slean_pack::held::{Found, Now, module_in};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::Duration;

    /// The core modules in `lib`'s directory `Init/Data/Nat`, each from its own `.olean` and `.ir`, in one
    /// pack in `dir`; their names.
    fn pack(lib: &std::path::Path, dir: &std::path::Path) -> Vec<slean_base::names::Name> {
        use slean_base::{modname, part};
        use slean_olean::image::Image;
        let below = std::path::Path::new("Init/Data/Nat");
        let mut names: Vec<_> = std::fs::read_dir(lib.join(below))
            .expect("the core's modules")
            .filter_map(|e| {
                let file = e.ok()?.file_name();
                modname::of_path(&below.join(file.to_str()?.strip_suffix(".olean")?))
            })
            .collect();
        names.sort();
        let packs: Vec<_> = names
            .iter()
            .map(|m| {
                let olean = modname::path(lib, m, part::Part::Olean);
                let img = Image::open_module(&olean).expect("a module");
                let ir = [olean.with_extension("ir.sig"), olean.with_extension("ir")];
                let ir = Image::open_chain(&ir).expect("its IR");
                let p = slean_pack::adapter::module_pack(m, &img, Some(&ir), Vec::new());
                slean_pack::raw::Pack::of_bytes(p.expect("its pack")).expect("a pack")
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
            slean_base::thread::spawn(move || {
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
        slean_base::thread::spawn(move || {
            let ext = lean_types::names::of(CodeExt::Functions.name());
            for m in names {
                let Ok(Some(Found::Held(held))) = module_in(&Now, &dir, &m) else {
                    panic!("{m} isn't in the pack");
                };
                let parts = |ir| slean_lean::env::pack_read::read(&held, ir, 3).expect("read");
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

/// Held by each test that frees a region, or goes by how many were freed: that's the process's.
#[cfg(test)]
fn regions_test_lock() -> slean_base::sync::MutexGuard<'static, ()> {
    static LOCK: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());
    LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

#[cfg(test)]
mod codes_of_modules_tests {
    use super::*;

    /// spec 015 FR36: files that have the same of a module share its codes. Another part of its data or of its code, another world, or another
    /// answer to whose it is, is another's; and nothing kept stays once regions are released.
    #[test]
    fn files_that_have_the_same_of_a_module_share_its_codes() {
        let _regions = regions_test_lock();
        let of = HasOf {
            data: 8,
            ir: 16,
            world: 5,
            leans: false,
        };
        let same = |a: HasOf, b: HasOf| Arc::ptr_eq(&codes_of(a), &codes_of(b));
        assert!(same(of, of));
        let others = [
            HasOf { data: 24, ..of },
            HasOf { ir: 0, ..of },
            HasOf { world: 6, ..of },
            HasOf { leans: true, ..of },
        ];
        for other in others {
            assert!(!same(of, other) && same(other, other));
        }
        let before = codes_of(of);
        slean_base::regions::count_freed();
        assert!(!Arc::ptr_eq(&before, &codes_of(of)));
    }
}

#[cfg(test)]
mod declarations_tests {
    use super::*;
    use slean_ir::types::Decl;

    /// An IR declaration: `f x_1 := let x_2 := g x_1; ret x_2`, or the extern `f` with the C function `f`.
    fn declaration(f: &str, is_extern: bool) -> LObj {
        let name = |s: &str| lean_types::names::object(&Name::from_dotted(s)).into_obj();
        let object = || LObj::boxed(7);
        let array = |x| LArray::from_vec(vec![x]).into_obj();
        let of = |tag, fields: Vec<LObj>| LObj::new_ctor_from(tag, fields, &[0; 8]);
        let param = of(0, vec![LObj::boxed(1), object()]);
        if is_extern {
            let entry = of(2, vec![name("c"), LString::new(f).into_obj()]);
            let entries = of(1, vec![entry, LObj::boxed(0)]);
            return of(1, vec![name(f), array(param), object(), entries]);
        }
        let arg = |x| of(0, vec![LObj::boxed(x)]);
        let calls = of(6, vec![name("g"), array(arg(1))]);
        let ret = of(10, vec![arg(2)]);
        let body = of(0, vec![LObj::boxed(2), object(), calls, ret]);
        let info = of(0, vec![LObj::boxed(0), LObj::boxed(0), LObj::boxed(2)]);
        of(0, vec![name(f), array(param), object(), body, info])
    }

    fn persistent(d: LObj) -> LObj {
        d.mark_persistent();
        d
    }

    /// The process keeps of an imported declaration what whoever calls it has to know, and never its body: that's whoever's who asked for it, and goes with him. (It kept each one that somebody had asked
    /// anything of, its body, too: 145 MB in a `lake build` after 2,600 of Mathlib's modules. Red before.)
    #[test]
    fn the_process_keeps_no_body() {
        let _regions = regions_test_lock();
        let d = persistent(declaration("f", false));
        let whole = decoded_decl(&d, false, || true).expect("a declaration");
        assert!(matches!(&*whole, Decl::Fdecl { body, .. } if body.instrs.len() == 1));
        assert_eq!(Arc::strong_count(&whole), 1, "it's kept");
        let alone = signature_of(&d, || true).expect("a declaration");
        assert!(matches!(&*alone, Decl::Fdecl { body, .. } if body.instrs.is_empty()));
        let signature = |d: &Decl| {
            (
                d.name().clone(),
                d.params().to_vec(),
                d.result_type().clone(),
            )
        };
        assert!(signature(&alone) == signature(&whole));
        // (the next one gets the same)
        let again = signature_of(&d, || true).expect("a declaration");
        assert!(Arc::ptr_eq(&alone, &again));
        // (one that can go is read each time)
        let d = declaration("f", false);
        assert_eq!(Arc::strong_count(&signature_of(&d, || true).unwrap()), 1);
    }

    /// An extern's C function is said by its entries, and so it is without its body, where its attribute says that it's one; a definition that has that form has none.
    #[test]
    fn the_attribute_says_what_is_c() {
        use slean_ir::types::Callable as _;
        let _regions = regions_test_lock();
        for is_extern in [true, false] {
            let d = persistent(declaration("f", true));
            let c = is_extern.then_some("f");
            assert_eq!(signature_of(&d, || is_extern).unwrap().names_in_c(), c);
            let whole = decoded_decl(&d, false, || is_extern).unwrap();
            assert_eq!(whole.names_in_c(), c);
        }
    }
}

#[cfg(test)]
mod names_from_files_tests {
    use super::*;

    /// spec 003 FR31: a name whose last part is no text, as a module's file can have one, isn't a name that's known. (Red
    /// first: whatever it was, its bytes were read as a text's, which ends the process.)
    #[test]
    fn a_part_that_is_no_text_is_no_known_names() {
        let name = |last: LObj| {
            let name = LObj::new_ctor(1, [LObj::boxed(0), last], 8);
            name.u64(0, 7).finish()
        };
        let known = Name::from_dotted("a");
        assert!(name_obj_eq(&name(LString::new("a").into_obj()), &known));
        let none = [
            LObj::boxed(0),
            LObj::boxed(1),
            LArray::<LObj>::new().into_obj(),
            name(LObj::boxed(0)),
        ];
        for part in none {
            assert!(!name_obj_eq(&name(part), &known));
        }
    }

    /// spec 003 FR31: a name whose number is no number, as a module's file can have one, isn't a name that's known. (Red
    /// first: whatever it was, it was read as a number, which ends the process: "Int: not a number".)
    #[test]
    fn a_number_that_is_no_number_is_no_known_names() {
        let name = |last: LObj| {
            let name = LObj::new_ctor(2, [LObj::boxed(0), last], 8);
            name.u64(0, 7).finish()
        };
        // (7 and 3 times 2^64)
        let long = Name::default().with(Part::Big("55340232221128654855"));
        let small = Name::default().with(Part::Num(5));
        assert!(name_obj_eq(&name(LObj::boxed(5)), &small));
        let big = Nat::from_limbs(&[7, 3]).into_obj();
        assert!(name_obj_eq(&name(big), &long));
        let none = [
            LString::new("5").into_obj(),
            LArray::<LObj>::new().into_obj(),
            name(LObj::boxed(5)),
        ];
        for part in none {
            assert!(!name_obj_eq(&name(part.clone()), &small));
            assert!(!name_obj_eq(&name(part), &long));
        }
    }
}

#[cfg(test)]
mod held_environments_tests {
    use super::*;

    /// spec 003 FR17: a session releases an environment that it holds, as a cache does, and forgets one that it has held since before a region
    /// was freed: its objects' counts may lie in that region, in the bytes of another file by now. (Red first: it read and wrote them, and
    /// 8 of 100 builds of files that import, free and write over a file ended by a signal.)
    #[test]
    fn a_held_environment_is_forgotten_once_a_region_was_freed() {
        let _regions = regions_test_lock();
        // (any objects do: nothing asks these for what they are)
        let object = || LObj::new_ctor(0, [LObj::boxed(0)], 0).finish();
        let (env, opts) = (object(), object());
        let both = || {
            let (env, opts) = (env.clone(), opts.clone());
            (LeanEnvironment::from_obj(env), Options::from_obj(opts))
        };
        // (one that a thread's interpreter keeps, too: it goes with that)
        let owned = || LeanEnv::of(Owned(slean_base::regions::Kept::of(both)));
        let count = || (env.rc(), opts.rc());
        let alone = count();
        drop(owned());
        assert_eq!(count(), alone, "released");
        let old = owned();
        slean_base::regions::count_freed();
        drop(old);
        assert_ne!(count(), alone, "forgotten");
        let held = || {
            let (env, opts) = both();
            SharedObjs::of(&env, &opts)
        };
        let before = {
            drop(held());
            count()
        };
        drop(held());
        assert_eq!(count(), before, "released");
        let old = held();
        slean_base::regions::count_freed();
        let of_old = count();
        assert_ne!(of_old, before);
        drop(old);
        assert_eq!(
            count(),
            of_old,
            "forgotten: nothing was written to the counts"
        );
        drop(held());
        assert_eq!(count(), of_old, "one that is held since is released");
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
