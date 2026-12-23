//! spec 015 FR77: the environment of the precompiled libraries that a run loads in memory
//! ([`crate::library`]): their modules, read from the files Lake names, over Lean's own library.
//!
//! A function of theirs is its module's: its name here says so ([`Name::of`]). A name without an owner is
//! a function of Lean's own library. Each name in the code of a module gets its owner as that code is read
//! ([`Linked::meant`]), so what the importing file, another library or another module declares under it is
//! nothing to it.
//!
//! The modules of the shared libraries that the run loads beside them are here too, for those in memory that import
//! them, but with no more than their functions' signatures: their code and their constants are the shared
//! library's, wherever they are used. (Its definitions say the same, but for what they compute once and keep, which
//! would be there twice.)

use super::*;
use crate::abi;
use crate::code::{Scope, compile_in, intern_in};
use crate::decode::DeclSig;
use crate::init_order::{self, Init};
use crate::jit::JitEnv;
use crate::library::{Failed, ModuleAt, Steps, Version, closure_object, closure_of};
use crate::name::{IrPhases, LEANS, Owner};
use crate::types::{DeclInfo, FnBody, Signature, Terminal};
use slean_base::name;
use slean_pack::held::Held;

/// The libraries' environment.
pub(crate) struct Linked {
    /// Which of the process's it is ([`crate::library::Library::number`]).
    number: u32,
    /// The modules: the libraries', then Lean's.
    files: FileEnv,
    own: Vec<Own>,
    places: FxMap<Name, usize>,
    owners: FxMap<Owner, usize>,
    /// The attributes in the data of Lean's modules in the pack that holds them whole, by their rows, as
    /// a constant of one is asked about ([`Linked::core_attrs`]).
    core_attrs: Vec<OnceLock<Result<Attrs, String>>>,
    /// What [`Linked::inlined`] gives of each module, once asked for.
    inlined: RwLock<FxMap<Name, Arc<FxSet<Name>>>>,
    /// What [`Linked::core_implement`] gives, once asked for.
    core_implement: OnceLock<Result<FxSet<Name>, String>>,
    no_attrs: Attrs,
    /// The modules of functions of Lean's own library ([`Linked::core_module`]).
    core_modules: RwLock<FxMap<Name, Option<Name>>>,
    /// Why a call cannot run whose name several modules declare ([`Linked::meant`]).
    unclear: RwLock<FxMap<Name, String>>,
    /// What closures over its functions say of them ([`closure_object`]), each one reference.
    closures: RwLock<FxMap<FnId, usize>>,
    codes: RwLock<FxMap<FnId, Option<Arc<Code>>>>,
    /// The declarations decoded so far, for the compiler.
    decoded: RwLock<FxMap<Name, Option<Arc<Decl>>>>,
    /// The signatures that the compiler asked for.
    signatures: RwLock<FxMap<Name, Option<Signature>>>,
    /// The names read of each module, for the declarations that are read of it next.
    decoders: Vec<slean_base::sync::Mutex<Decoder>>,
    /// This environment, once shared, for compiling code just in time.
    me: OnceLock<std::sync::Weak<Linked>>,
}

/// A module of the libraries.
struct Own {
    owner: Owner,
    /// Which build it is.
    version: Version,
    /// The shared libraries that have it, none for one in memory, and the one whose code of it runs, once asked for
    /// ([`Linked::object`]).
    shared: Vec<PathBuf>,
    object: OnceLock<Option<abi::Object>>,
    /// Its attributes, those of what it hides from its importers too, as they are first asked for.
    attrs: OnceLock<Result<Attrs, String>>,
    /// [`Linked::seen_by`], once asked for.
    sees: OnceLock<Result<FxSet<Name>, String>>,
}

/// The module `m`, and the hashes of the names it declares: an error where its files are of another build than `m`
/// says.
fn read_module(m: &ModuleAt) -> Result<(Module, Vec<u64>, Version), String> {
    let e = |e: String| format!("{}: {e}", m.name);
    let code = match &m.ir[..] {
        [sig, ir] => Some(open_code(sig, ir)),
        files => files.last().map(|ir| open_ir(ir)),
    };
    let code = code.transpose().map_err(e)?;
    let (img, olean, version, identity) = if let Some(pack) = m.pack() {
        let src = PackSrc::open(pack).map_err(e)?;
        let row = src.module_row(&m.name);
        let row = row.ok_or_else(|| e(format!("not in {}", pack.display())))?;
        let img = code.unwrap_or_else(|| Src::Pack(src.clone(), row));
        let key = src.pack_key();
        let (version, identity) = (m.version_in(key), m.identity_in(key));
        (img, Olean::Pack(src, row), version, identity)
    } else {
        let olean = m.files.first().ok_or_else(|| e("it has no file".into()))?;
        let img = match code {
            Some(code) => code,
            None => {
                let open = || Image::open_chain(&[olean]).map_err(err(olean));
                Src::Image(shared_image(std::slice::from_ref(olean), open).map_err(e)?)
            }
        };
        let version = m.current()?;
        (img, Olean::Parts(m.files.clone()), version, version)
    };
    if version != m.version {
        return Err(format!(
            "the module `{}` of a precompiled library was built again since Lake listed it: run Lake again",
            m.name
        ));
    }
    let (module, hashes) = Module::read(m.name.clone(), img, olean, &mut Decoder::new())?;
    Ok((module, hashes, identity))
}

/// The attributes of the module `row` of the pack `src`.
fn core_attrs_of(src: &Arc<PackSrc>, row: u32) -> Result<Attrs, String> {
    let part = src.olean_part(row).ok_or("a module without its data")?;
    let (tt, values) = src.views()?;
    let r = Ref::Value(part.entries);
    Module::attrs_in(&Md::Pack(PackObj { src, tt, values, r }, part))
}

/// Whether the module whose files are `root` with an ending has one that says its code, or there may be one of a module
/// below it.
fn has_files(root: &Path) -> bool {
    let mut parts = [Part::Olean, Part::Ir, Part::Slean].into_iter();
    root.is_dir() || parts.any(|part| part.at(root).is_file())
}

/// The row that stands for all the modules of a pack ([`Linked::add_core`]).
const WHOLE: u32 = u32::MAX;

impl Linked {
    /// The environment of the libraries `number`: the modules `modules`, each in the shared libraries that
    /// `shared` names or, without any, in memory, read from the files they name; and Lean's own library, found
    /// under `dirs` (the modules alone without any).
    pub fn open(
        number: u32,
        modules: &[ModuleAt],
        shared: &[Vec<PathBuf>],
        dirs: &[PathBuf],
    ) -> Result<Linked, String> {
        let mut linked = Linked {
            number,
            files: FileEnv::empty(),
            own: Vec::new(),
            places: FxMap::default(),
            owners: FxMap::default(),
            core_attrs: Vec::new(),
            inlined: Default::default(),
            core_implement: OnceLock::new(),
            no_attrs: Attrs::default(),
            core_modules: Default::default(),
            unclear: Default::default(),
            closures: Default::default(),
            codes: Default::default(),
            decoded: Default::default(),
            me: OnceLock::new(),
            signatures: Default::default(),
            decoders: Vec::new(),
        };
        let mut read =
            slean_base::concurrency::par_map(modules.len(), |i| read_module(&modules[i]));
        for ((m, shared), read) in modules.iter().zip(shared).zip(read.drain(..)) {
            let (module, hashes, identity) = read?;
            linked.files.push(module, hashes, None);
            let owner = Owner::of(&m.name, identity);
            linked.places.insert(m.name.clone(), linked.own.len());
            linked.owners.insert(owner, linked.own.len());
            linked.own.push(Own {
                owner,
                version: m.version,
                shared: shared.clone(),
                object: OnceLock::new(),
                attrs: OnceLock::new(),
                sees: OnceLock::new(),
            });
        }
        if !dirs.is_empty() {
            linked.add_core(dirs, &mut Decoder::new())?;
        }
        linked.files.by_hash.sort_unstable();
        let decoders = linked.files.mods.iter().map(|_| Default::default());
        linked.decoders = decoders.collect();
        Ok(linked)
    }

    /// Lean's own library, for the code of a library: the pack of a toolchain that holds it whole, as
    /// one module, whose declarations are found by their names (nothing read of the others); else the
    /// modules the library's import, or all of them where there is no library. Every import is one of them, or in the
    /// library. (A toolchain whose library somebody changed has files beside the pack, which stand for the pack's modules
    /// of those names, as wherever modules are read.)
    fn add_core(&mut self, dirs: &[PathBuf], dec: &mut Decoder) -> Result<(), String> {
        let prelude = Name::from(name!("Init.Prelude"));
        let changed = || {
            dirs.iter()
                .any(|dir| LEANS.iter().any(|root| has_files(&dir.join(root.text()))))
        };
        let whole = match find(dirs, &prelude)?.and_then(|place| place.data) {
            Some(Found::Held(Held::Package(pack, _))) if !changed() => {
                Some(PackSrc::open(&pack)?)
            }
            _ => None,
        };
        let mut seen: FxSet<Name> = self.places.keys().cloned().collect();
        if self.own.is_empty() && whole.is_none() {
            for root in LEANS.map(Name::from) {
                if FileEnv::has_module(dirs, &root) {
                    self.files.load_module(&root, dirs, &mut seen, dec)?;
                }
            }
        }
        for i in 0..self.own.len() {
            for (import, _) in self.files.mods[i].imports.clone() {
                match &whole {
                    None => self.files.load_module(&import, dirs, &mut seen, dec)?,
                    Some(src) => {
                        if seen.insert(import.clone()) && src.module_row(&import).is_none() {
                            let m = &self.files.mods[i].name;
                            return Err(format!(
                                "{m} imports {import}, which is not among the modules to load"
                            ));
                        }
                    }
                }
            }
        }
        if let Some(src) = whole {
            let rows = 0..src.module_count();
            self.core_attrs = rows.map(|_| OnceLock::new()).collect();
            self.files.mods.push(Module {
                name: Name::from(name!("Init")),
                library: true,
                img: Src::Pack(src.clone(), WHOLE),
                olean: Olean::Pack(src, WHOLE),
                package: None,
                is_module_ir: true,
                imports: Vec::new(),
                inits: Vec::new(),
                decls: Vec::new(),
                attrs: OnceLock::new(),
                named_as_closed_terms: OnceLock::new(),
            });
        }
        Ok(())
    }

    /// It, once shared, which compiles code just in time.
    pub fn shared(self) -> Arc<Linked> {
        let env = Arc::new(self);
        let _ = env.me.set(Arc::downgrade(&env));
        env
    }

    /// The place of the libraries' module `m`.
    pub fn place(&self, m: &Name) -> Option<usize> {
        self.places.get(m).copied()
    }

    /// Whether a shared library has module `i`.
    pub fn is_shared(&self, i: usize) -> bool {
        !self.own[i].shared.is_empty()
    }

    /// The object of this process that has the code of the shared library's module `i`: of the libraries that have it,
    /// the one whose initializer of the module this process runs.
    pub fn object(&self, i: usize) -> Option<abi::Object> {
        let object = self.own[i].object.get_or_init(|| {
            let init = self.initializer(i, IrPhases::All);
            let of = |file: &PathBuf| {
                let file = std::fs::canonicalize(file).ok()?;
                abi::Object::library(&file, &init).filter(|o| o.runs(&init))
            };
            self.own[i].shared.iter().find_map(of)
        });
        object.clone()
    }

    /// Why the code of the shared libraries is not what their modules say, if so: one of their functions has the name in C
    /// of another one, which other code calls. (spec 003 FR25: with shared libraries alone, the importing file runs the
    /// definitions then. Libraries in memory and the shared ones have to have the same constants.)
    pub fn wrong_in_c(&self) -> Result<Option<String>, String> {
        let shared: Vec<usize> = (0..self.own.len()).filter(|i| self.is_shared(*i)).collect();
        let mut exports = FxSet::default();
        let mut objects = Vec::new();
        for &i in &shared {
            let m = &self.files.mods[i].name;
            for (f, c) in &self.own_attrs(i)?.exports {
                if abi::LIBM_NATIVES.contains(&c.as_str()) || abi::is_called_by_any(c) {
                    return Ok(Some(format!(
                        "`{f}` of the module `{m}`, which is in a shared library, is exported as `{c}`, the name of a \
                         function of Lean's or of the C library's: give it one of its own"
                    )));
                }
                exports.insert(c.as_str());
            }
            // Its initializer is called by its name in C, by those of the modules that import it and by Lean.
            for phase in [IrPhases::All, IrPhases::Runtime, IrPhases::Comptime] {
                let init = self.initializer(i, phase);
                let got = abi::lookup_symbol(&init);
                let its = self.object(i).map(|o| o.symbol(&init));
                if !got.is_null() && its != Some(got) {
                    return Ok(Some(format!(
                        "the module `{m}` is in the shared library {}, and the function that initializes it, `{init}`, \
                         comes from {}, which has one of that name too",
                        self.own[i].shared[0].display(),
                        file_of(got)
                    )));
                }
            }
            objects.extend(self.object(i).filter(|o| !objects.contains(o)));
        }
        // What one library calls of another is the first function of that name that the process has, whoever brought it.
        // (`leanc` links with `-Bsymbolic`: what a library has itself, it calls.)
        let files = if shared.is_empty() {
            Vec::new()
        } else {
            abi::native_files()
        };
        let mut names: Vec<(usize, FxMap<String, Name>)> = Vec::new();
        for file in &files {
            for c in crate::jit::shim::undefined_symbols(file)? {
                if !c.starts_with(slean_base::symbol::OF_A_PACKAGE) && !exports.contains(c.as_str())
                {
                    continue;
                }
                // (most often one of them has it, and it is that one's)
                let got = abi::lookup_symbol(&c);
                let its: Vec<_> = objects
                    .iter()
                    .map(|o| o.symbol(&c))
                    .filter(|p| !p.is_null())
                    .collect();
                if its.len() < 2 && its.iter().all(|p| *p == got) {
                    continue;
                }
                if names.is_empty() {
                    let of = |&i: &usize| Ok::<_, String>((i, self.c_names(i)?));
                    names = shared.iter().map(of).collect::<Result<_, _>>()?;
                }
                for (i, f) in names.iter().filter_map(|(i, of)| Some((*i, of.get(&c)?))) {
                    // (an extern's function, and what C code calls, is whichever the process has)
                    let m = &self.files.mods[i].name;
                    let has = |j: &&usize| {
                        let mut of = self.own[**j].shared.iter();
                        of.any(|of| std::fs::canonicalize(of).is_ok_and(|of| of == *file))
                    };
                    let mut means = false;
                    for &j in shared.iter().filter(has) {
                        means = means || self.can_mean(j, m, f)?;
                    }
                    if means && self.object(i).is_some_and(|o| o.symbol(&c) != got) {
                        return Ok(Some(format!(
                            "{} calls `{f}` of the module `{m}` by its name in C, `{c}`, and gets the function that {} \
                             has under that name: give one of them another name",
                            file.display(),
                            file_of(got)
                        )));
                    }
                }
            }
        }
        Ok(None)
    }

    /// The C function that initializes module `i` for `phase`.
    fn initializer(&self, i: usize, phase: IrPhases) -> String {
        let m = &self.files.mods[i];
        crate::name::module_init_fn_name(&m.name, m.package.as_deref(), phase)
    }

    /// Runs the initializer of the shared library's module `i` for `phase`, which runs those of its imports.
    pub fn initialize_shared(&self, i: usize, phase: IrPhases) -> Result<(), Failed> {
        let init = self.initializer(i, phase);
        let f = self
            .object(i)
            .map_or(std::ptr::null_mut(), |o| o.symbol(&init));
        if f.is_null() {
            let m = &self.files.mods[i].name;
            return Err(format!("the shared library of the module `{m}` is not loaded").into());
        }
        // SAFETY: a module's initializer, `lean_object *(uint8_t builtin)`, which returns an owned IO result.
        unsafe {
            let f = std::mem::transmute::<
                *mut std::ffi::c_void,
                unsafe extern "C-unwind" fn(u8) -> Obj,
            >(f);
            let r = f(1);
            if abi::lean_io_result_is_ok(r) {
                abi::lean_dec(r);
                return Ok(());
            }
            let e = abi::lean_ctor_get(r, 0);
            abi::lean_inc(e);
            abi::lean_dec_ref(r);
            Err(Failed::Io(e))
        }
    }

    /// The name here of the function `f` that module `i` declares.
    pub fn owned(&self, i: usize, f: &Name) -> Name {
        f.of(self.own[i].owner)
    }

    /// Whether module `i` is one of the module system, and its imports, with whether each is `meta`.
    pub fn header(&self, i: usize) -> (bool, &[(Name, bool)]) {
        let m = &self.files.mods[i];
        (m.is_module_ir, &m.imports)
    }

    /// All the attributes of the libraries' module `i`.
    fn own_attrs(&self, i: usize) -> Result<&Attrs, String> {
        let m = &self.files.mods[i];
        let read = || Ok(m.with_olean(true, Module::attrs_in)?.unwrap_or_default());
        let attrs = self.own[i].attrs.get_or_init(read);
        attrs.as_ref().map_err(Clone::clone)
    }

    /// The attributes of the module of Lean's own library that declares the constant `f`: only that one's
    /// are read of a pack that holds the library whole. (All 2,400 modules' take 80 ms.)
    fn core_attrs(&self, f: &Name) -> Result<&Attrs, String> {
        let Some((m, _)) = self.find_core(f) else {
            return Ok(&self.no_attrs);
        };
        let Olean::Pack(src, WHOLE) = &self.files.mods[m].olean else {
            return self.files.mods[m].attrs();
        };
        let Some(row) = src.module_of(f)? else {
            return Ok(&self.no_attrs);
        };
        let of = self.core_attrs.get(row as usize);
        let of = of.ok_or("a module's row past the last")?;
        let attrs = of.get_or_init(|| core_attrs_of(src, row));
        attrs.as_ref().map_err(Clone::clone)
    }

    /// Whether the module `m` of Lean's own library initializes something but what it imports; `None` where it has no such
    /// module.
    pub fn core_initializes(&self, m: &Name) -> Result<Option<bool>, String> {
        let core = &self.files.mods[self.own.len()..];
        let initializes =
            |m: &Module| Ok(!m.inits.is_empty() || !m.attrs()?.builtin_inits.is_empty());
        let Some(Olean::Pack(src, WHOLE)) = core.first().map(|m| &m.olean) else {
            return core
                .iter()
                .find(|c| c.name == *m)
                .map(initializes)
                .transpose();
        };
        let Some(row) = src.module_row(m) else {
            return Ok(None);
        };
        let (img, olean) = (Src::Pack(src.clone(), row), Olean::Pack(src.clone(), row));
        let (module, _) = Module::read(m.clone(), img, olean, &mut Decoder::new())?;
        initializes(&module).map(Some)
    }

    /// The function `f` of Lean's own library.
    fn find_core(&self, f: &Name) -> Option<(usize, At)> {
        let own = self.own.len();
        match &self.files.mods.get(own)?.img {
            Src::Pack(src, WHOLE) => src.ir_row(f).map(|r| (own, At::Row(Ref::Value(r)))),
            _ => self.files.declared(f).find(|(m, _)| *m >= own),
        }
    }

    /// The module that declares `f`, and where: what it declares last (`IR.addDecl` replacing a
    /// declaration's IR).
    fn find(&self, f: &Name) -> Option<(usize, At)> {
        let Some(owner) = f.owner() else {
            return self.find_core(f);
        };
        let i = *self.owners.get(&owner)?;
        let f = f.plain();
        self.files.declared(&f).filter(|(m, _)| *m == i).last()
    }

    /// The imports of the module `m`, of the libraries or of Lean's own library.
    fn imports_of(&self, m: &Name) -> Result<Vec<(Name, [bool; 3])>, String> {
        let read = |img: &Src| img.with_md(|md| md.imports(&mut Decoder::new()));
        let mods = &self.files.mods;
        let imports = match (self.place(m), mods.get(self.own.len())) {
            (Some(i), _) => read(&mods[i].img),
            (
                None,
                Some(Module {
                    img: Src::Pack(src, WHOLE),
                    ..
                }),
            ) => {
                let row = src
                    .module_row(m)
                    .ok_or_else(|| "it is not there".to_string());
                row.and_then(|row| read(&Src::Pack(src.clone(), row)))
            }
            (None, _) => match mods.iter().find(|of| of.name == *m) {
                Some(of) => read(&of.img),
                None => Err("it is not there".into()),
            },
        };
        imports.map_err(|e| format!("{m}: {e}"))
    }

    /// The modules that module `i` has declarations of, as it imports them (`importModulesCore`'s walk): each
    /// import; what those import publicly, or all that they do, where one is `meta` or `import all`; and all
    /// that it reaches, outside the module system.
    fn seen_by(&self, i: usize) -> Result<&FxSet<Name>, String> {
        /// How much is imported of a module: all of it, its data, its IR with that of all it imports.
        type Flags = [bool; 3];
        let find = || {
            let m = &self.files.mods[i];
            let every = !m.is_module_ir;
            let mut seen: FxMap<Name, Flags> = FxMap::default();
            let mut todo: Vec<(Name, Flags)> = vec![(m.name.clone(), [true, true, false])];
            while let Some((m, [whole, data, ir])) = todo.pop() {
                for (import, [all, exported, meta]) in self.imports_of(&m)? {
                    let data = data && (exported || whole);
                    let whole = every || whole && all;
                    let ir = ir || data && meta;
                    if !data && !ir && !whole {
                        continue;
                    }
                    let known = seen.entry(import.clone()).or_default();
                    let now = [whole || known[0], data || known[1], ir || known[2]];
                    if *known != now {
                        *known = now;
                        todo.push((import, now));
                    }
                }
            }
            Ok(seen.into_keys().collect())
        };
        let seen = self.own[i].sees.get_or_init(find);
        seen.as_ref().map_err(Clone::clone)
    }

    /// The module of Lean's own library that declares the function `f`, which its library has.
    fn core_module(&self, f: &Name) -> Result<Option<Name>, String> {
        if let Some(known) = self.core_modules.read().unwrap().get(f) {
            return Ok(known.clone());
        }
        let found = match self.find_core(f) {
            None => None,
            Some((m, at)) => match (&self.files.mods[m].img, at) {
                (Src::Pack(src, WHOLE), At::Row(Ref::Value(row))) => {
                    let has = |m: u32| {
                        let decls = Src::Pack(src.clone(), m)
                            .with_md(|md| md.entries(name!("Lean.IR.declMapExt")))?;
                        let is = |at: &At| matches!(at, At::Row(Ref::Value(r)) if *r == row);
                        Ok::<_, String>(decls.iter().any(is))
                    };
                    // (that of the constant it is made for, most often)
                    let mut hint = f.clone();
                    let mut of = None;
                    while of.is_none() && !hint.is_anonymous() {
                        of = src.module_of(&hint)?;
                        hint = hint.prefix();
                    }
                    let mut found = None;
                    for m in of.into_iter().chain(0..src.module_count()) {
                        if has(m)? {
                            found = src.module_name(m);
                            break;
                        }
                    }
                    found
                }
                _ => Some(self.files.mods[m].name.clone()),
            },
        };
        let mut known = self.core_modules.write().unwrap();
        known.insert(f.clone(), found.clone());
        Ok(found)
    }

    /// The modules that have a function `f`, by their places: Lean's own library as the one after the
    /// libraries'.
    fn having(&self, f: &Name) -> Vec<usize> {
        let lean = self.own.len();
        let of = self.files.declared(f).map(|(m, _)| m);
        let mut by: Vec<usize> = of.filter(|m| *m < lean).collect();
        by.dedup();
        by.extend(self.find_core(f).map(|_| lean));
        by
    }

    /// spec 015 FR78: why it cannot be told what module `i` declares as `f`, if it cannot: it has two functions of that name,
    /// or two `g` where `f` is `g._boxed`, whose code is not the same. (`Lean.compileDecl` of a function that has
    /// code already gives it the same again.)
    fn declares_two(&self, i: usize, f: &Name) -> Result<Option<String>, String> {
        for f in with_unboxed(f) {
            let its = self.files.declared(&f).filter(|(m, _)| *m == i);
            let its: Vec<At> = its.map(|(_, p)| p).collect();
            if its.len() < 2 {
                continue;
            }
            let read = its.into_iter().map(|p| self.written_at(i, p, &f));
            let read = read.collect::<Result<Vec<Decl>, String>>()?;
            if read.windows(2).any(|two| two[0] != two[1]) {
                let m = &self.files.mods[i].name;
                return Ok(Some(format!(
                    "cannot tell which function `{f}` is: the precompiled module `{m}` has two of that name. \
                     {RENAME}"
                )));
            }
        }
        Ok(None)
    }

    /// spec 015 FR78: the function that module `i` calls by the name `f`, or partially applies (`closed_over`): that of the
    /// one module that has it, of those that module `i` sees.
    ///
    /// An error where it sees several. Lean's compiler makes names that a program may declare too (`g._redArg`
    /// of a function `g`), and takes the function that Lean finds first under a name, whichever is meant: no
    /// type and no term tells. A closure over a function `g` runs its boxed version where it has one, by the
    /// `g` that Lean finds first: its name `g._boxed` is as unclear as `g` is. A function that module `i` does
    /// not see counts where the compiler may have put its name there ([`Linked::can_mean`]).
    pub fn meant(&self, i: usize, f: &Name, closed_over: bool) -> Result<Name, String> {
        let names = match closed_over {
            true => with_unboxed(f),
            false => vec![f.clone()],
        };
        self.one_of(i, f, &names, &|m, f| self.can_mean(i, m, f))
    }

    /// The function that module `i` names as `f` in an `[init]` attribute: one that it sees, since its source has the name.
    pub fn named(&self, i: usize, f: &Name) -> Result<Name, String> {
        let sees = |m: &Name, _: &Name| Ok(self.seen_by(i)?.contains(m));
        self.one_of(i, f, std::slice::from_ref(f), &sees)
    }

    /// The function `f` that module `i` uses, by one of `names`: that of the one module that has it, or of the one where
    /// several have it which is `i` itself or `may` be meant.
    fn one_of(
        &self,
        i: usize,
        f: &Name,
        names: &[Name],
        may: &dyn Fn(&Name, &Name) -> Result<bool, String>,
    ) -> Result<Name, String> {
        let lean = self.own.len();
        let mut by: Vec<(usize, &Name)> = Vec::new();
        for f in names {
            by.extend(self.having(f).into_iter().map(|m| (m, f)));
        }
        let of = |m: usize| match m == lean {
            true => f.clone(),
            false => self.owned(m, f),
        };
        match by[..] {
            [] => return Err(format!("(interpreter) unknown declaration '{f}'")),
            [(first, _), ref rest @ ..] if rest.iter().all(|(m, _)| *m == first) => {
                return Ok(of(first));
            }
            _ => {}
        }
        let mut left: Vec<(usize, Name, &Name)> = Vec::new();
        for &(m, f) in &by {
            let name = match m == lean {
                true => self.core_module(f)?,
                false => Some(self.files.mods[m].name.clone()),
            };
            // (one that is not found is taken for one that is meant)
            if m == i || name.as_ref().map_or(Ok(true), |m| may(m, f))? {
                left.push((m, name.unwrap_or_else(|| Name::from(name!("Lean"))), f));
            }
        }
        match left[..] {
            [(first, ..), ref rest @ ..] if rest.iter().all(|(m, ..)| *m == first) => Ok(of(first)),
            _ => {
                let which = left.iter().map(|(_, m, f)| format!("`{f}` of `{m}`"));
                let which: Vec<String> = which.collect();
                let which = match which.is_empty() {
                    // (its code was made with other imports than it has now)
                    true => "several modules that it does not import have one".to_string(),
                    false => which.join(" or "),
                };
                let m = &self.files.mods[i].name;
                Err(format!(
                    "cannot tell which function the precompiled module `{m}` uses as `{f}`: {which}. {RENAME}"
                ))
            }
        }
    }

    /// Whether the code of module `i` may mean the function `f` of the module `m` by its name: it sees that one, or the
    /// compiler may have put the name there though it doesn't. It writes one of the functions that it made of `h`
    /// (`h._redArg`) as well as `h`, and it writes them, by their names alone,
    ///
    /// - for a call of `@[implemented_by h] g`, where a module that is seen says that of `h`, and sees `m`;
    /// - with what it inlines or specializes, where a module that is seen holds a body for that which names `h`
    ///   ([`Linked::inlined`]), and imports `m`, directly or through others. Another attribute can have brought it there
    ///   (`@[csimp]`), or a body that was inlined in turn.
    fn can_mean(&self, i: usize, m: &Name, f: &Name) -> Result<bool, String> {
        let sees = self.seen_by(i)?;
        if sees.contains(m) {
            return Ok(true);
        }
        let has = |names: &FxSet<Name>| {
            let mut h = f.clone();
            while !h.is_anonymous() && !names.contains(&h) {
                h = h.prefix();
            }
            !h.is_anonymous()
        };
        for (j, by) in self.files.mods[..self.own.len()].iter().enumerate() {
            if sees.contains(&by.name)
                && has(&self.own_attrs(j)?.implement)
                && (by.name == *m || self.seen_by(j)?.contains(m))
            {
                return Ok(true);
            }
        }
        if self.place(m).is_none() && has(self.core_implement()?) {
            return Ok(true);
        }
        for by in sees.iter().filter(|by| self.may_import(by, m)) {
            if has(&*self.inlined(by)?) && self.imports(by, m)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether the module `by` can import `m` at all: one of Lean's own library imports no other one.
    fn may_import(&self, by: &Name, m: &Name) -> bool {
        self.place(by).is_some() || self.place(m).is_none()
    }

    /// Whether the module `by` imports `m`, directly or through others, whatever each of them lets be seen.
    fn imports(&self, by: &Name, m: &Name) -> Result<bool, String> {
        let mut met = FxSet::default();
        let mut todo = vec![by.clone()];
        while let Some(of) = todo.pop() {
            for (import, _) in self.imports_of(&of)? {
                if import == *m {
                    return Ok(true);
                }
                if self.may_import(&import, m) && met.insert(import.clone()) {
                    todo.push(import);
                }
            }
        }
        Ok(false)
    }

    /// The functions named by the compiled bodies that the module `m`, of the libraries or of Lean's own library, holds for
    /// others to inline and specialize.
    fn inlined(&self, m: &Name) -> Result<Arc<FxSet<Name>>, String> {
        if let Some(known) = self.inlined.read().unwrap().get(m) {
            return Ok(known.clone());
        }
        let lean = self.files.mods.get(self.own.len());
        let names = match (self.place(m), lean.map(|of| &of.olean)) {
            (None, Some(Olean::Pack(src, WHOLE))) => {
                let row = src.module_row(m).ok_or("it is not there")?;
                let part = src.olean_part(row).ok_or("a module without its data")?;
                let (tt, values) = src.views()?;
                let r = Ref::Value(part.entries);
                inlined_in(&Md::Pack(PackObj { src, tt, values, r }, part))
            }
            (place, _) => {
                let of = place.or_else(|| self.files.mods.iter().position(|of| of.name == *m));
                let of = of.ok_or("it is not there")?;
                self.files.mods[of].inlined()
            }
        };
        let names = Arc::new(names.map_err(|e| format!("{m}: {e}"))?);
        self.inlined
            .write()
            .unwrap()
            .insert(m.clone(), names.clone());
        Ok(names)
    }

    /// The functions that calls of others run in Lean's own library.
    fn core_implement(&self) -> Result<&FxSet<Name>, String> {
        let read = || {
            let mut all = FxSet::default();
            for m in &self.files.mods[self.own.len()..] {
                let Olean::Pack(src, WHOLE) = &m.olean else {
                    all.extend(m.attrs()?.implement.iter().cloned());
                    continue;
                };
                for row in 0..src.module_count() {
                    all.extend(core_attrs_of(src, row)?.implement);
                }
            }
            Ok(all)
        };
        let all = self.core_implement.get_or_init(read);
        all.as_ref().map_err(Clone::clone)
    }

    /// The IR declaration `f`, which is at `p` in module `m`, as its file has it.
    fn written_at(&self, m: usize, p: At, f: &Name) -> Result<Decl, String> {
        // (the names that it has read of the module, for the next)
        let mut decoder = self.decoders[m].lock().unwrap();
        let decode = |o: AnyObj<'_>| decoder.decl(o, Some(f.clone()));
        let d = self.files.mods[m].img.with(p, decode)?;
        d.map_err(|e| format!("decoding the IR of {f}: {e}"))
    }

    /// The IR declaration `f`; with `body`, the names in its body are the functions they mean
    /// ([`Linked::meant`]). One that nothing can be found for has a name that says why when it is called, and
    /// so has all that a module declares twice ([`Linked::declares_two`]). A shared library's has no body.
    fn decl(&self, f: &Name, body: bool) -> Option<Decl> {
        let (m, p) = self.find(f)?;
        let d = self.written_at(m, p, f);
        let mut d = d.unwrap_or_else(|e| crate::interp::throw(e));
        if !body || f.owner().is_none() {
            return Some(d);
        }
        if let Some(why) = self.declares_two(m, &f.plain()).unwrap_or_else(Some) {
            return Some(self.refused(&d, why));
        }
        // (a shared library's: its native code, or an error)
        if self.is_shared(m) {
            return Some(match d {
                Decl::Fdecl {
                    name, params, ty, ..
                } => Decl::Extern {
                    name,
                    params,
                    ty,
                    ext: vec![crate::types::ExternEntry::Opaque],
                },
                d => d,
            });
        }
        if let Decl::Fdecl { body, .. } = &mut d {
            body.map_callees(&mut |g, closed_over| {
                self.meant(m, g, closed_over)
                    .unwrap_or_else(|why| self.no_function(g, why))
            });
        }
        Some(d)
    }

    /// `d` as a function that only says why it cannot run.
    fn refused(&self, d: &Decl, why: String) -> Decl {
        Decl::calling(d.name().clone(), d, self.no_function(d.name(), why))
    }

    /// The name of no function, for `f`: a call of it is the error `why`.
    fn no_function(&self, f: &Name, why: String) -> Name {
        let f = f.of(Owner::UNCLEAR);
        self.unclear.write().unwrap().insert(f.clone(), why);
        f
    }

    /// The code of `f` ([`Env::code`]), which was not asked for yet.
    fn new_code(&self, f: FnId) -> Option<Arc<Code>> {
        let name = name_of(f);
        if name.owner() == Some(Owner::UNCLEAR) {
            return None;
        }
        // spec 015 FR74: a function of Lean's own library is one, whoever names it.
        let core = intern_in(Scope::Library, &name);
        if core != f && name.owner().is_none() {
            return self.code(core);
        }
        let (m, p) = self.find(&name)?;
        let code = self.lazy_code(&name, m, p).transpose().unwrap_or_else(|| {
            let d = self.decl(&name, true);
            compile_in(
                Scope::Library,
                &d.ok_or_else(|| format!("no function {name}"))?,
            )
        });
        let mut code = code.unwrap_or_else(|e| crate::interp::throw(e));
        if name.owner().is_some() {
            code.library = self.number;
        }
        Some(Arc::new(code))
    }

    /// Whether stock Lean links the C function that `d` names: of a function of Lean's library, and of a package's
    /// extern that slean runs without the package's C.
    fn links(&self, d: &Decl) -> bool {
        match d.name().owner() {
            None => self.find_core(d.name()).is_some(),
            Some(_) => crate::c_types::links(d),
        }
    }

    /// The declaration `f`, which is at `p` in module `m`, without its body.
    fn signature_at(&self, m: usize, p: At, f: &Name) -> Result<DeclSig, String> {
        let mut decoder = self.decoders[m].lock().unwrap();
        let read = |o: AnyObj<'_>| decoder.decl_signature(o, Some(f.clone()));
        let d = self.files.mods[m].img.with(p, read)?;
        d.map_err(|e| format!("decoding the IR of {f}: {e}"))
    }

    /// The code of the function `f`, which is at `p` in module `m`, whose body is read when it first runs: `None` for
    /// one without a body, and for one that cannot run, whose body says why.
    fn lazy_code(&self, f: &Name, m: usize, p: At) -> Result<Option<Code>, String> {
        let Some(me) = self.me.get().cloned() else {
            return Ok(None);
        };
        if f.owner().is_some() && (self.is_shared(m) || self.declares_two(m, &f.plain())?.is_some())
        {
            return Ok(None);
        }
        let signature = self.signature_at(m, p, f)?;
        if signature.is_extern {
            return Ok(None);
        }
        let name = f.clone();
        let body = move || {
            let env = me.upgrade().ok_or("its library is not loaded any more")?;
            let d = env.decl(&name, true);
            crate::code::compile_body(&d.ok_or("no such function")?, Scope::Library)
        };
        Code::lazy(signature, 0, Scope::Library, Box::new(body)).map(Some)
    }

    /// What the initializers of module `i` do, by its files alone ([`init_order::listed`]): that of its
    /// runtime phase and that of its `meta` one, or its only one.
    pub fn listed_steps(&self, i: usize) -> Result<Steps, String> {
        let m = &self.files.mods[i];
        let steps = || {
            let attrs = self.own_attrs(i)?;
            let at = m.olean.starts(&m.name)?;
            let inits = |builtin| move |(d, by): &(Name, Name)| (d.clone(), by.clone(), builtin);
            let regular = m.inits.iter().map(inits(false));
            let inits: Vec<Init> = attrs
                .builtin_inits
                .iter()
                .map(inits(true))
                .chain(regular)
                .collect();
            let decls = sorted_decls(m.decl_names(&mut Decoder::new())?);
            let body = |d: &Name| JitEnv::body(self, d);
            let is_constant = |d: &&Name| {
                !m.is_closed_term(d)
                    && !inits.iter().any(|init| init.0 == **d)
                    && (body(&self.owned(i, d))).is_some_and(
                        |d| matches!(&*d, Decl::Fdecl { params, .. } if params.is_empty()),
                    )
            };
            let consts: Vec<&Name> = decls.iter().filter(is_constant).collect();
            let of_package = |d: &Decl| crate::types::Callable::name(d).owner().is_some();
            let impure = |c: &Name| init_order::impure(&self.owned(i, c), &body, &of_package);
            let of_phase = |meta: bool| {
                let its = |d: &Name| !m.is_module_ir || attrs.meta.contains(d) == meta;
                let inits: Vec<&Init> = inits.iter().filter(|init| its(&init.0)).collect();
                let consts = consts.iter().filter(|d| its(d)).map(|d| (*d).clone());
                init_order::listed(&inits, consts.collect(), &at, &impure)
            };
            let meta = if m.is_module_ir {
                of_phase(true)?
            } else {
                Vec::new()
            };
            Ok::<Steps, String>([of_phase(false)?, meta])
        };
        steps().map_err(|e| {
            let file = match &m.olean {
                Olean::Pack(src, _) => Some(src.path.clone()),
                Olean::Parts(files) => files.first().cloned(),
                _ => None,
            };
            let file = file.unwrap_or_else(|| "its files".into());
            format!(
                "cannot load `{}`, a module of a precompiled library: {e}. Build it again: remove {} \
                 and run `lake build`",
                m.name,
                file.display()
            )
        })
    }

    /// The externs of the libraries' module `i`, and the definitions it exports, each with its name in C.
    pub fn in_c(&self, i: usize) -> Result<(Vec<Decl>, Vec<(String, Decl)>), String> {
        let m = &self.files.mods[i];
        let mut dec = Decoder::new();
        let mut externs = Vec::new();
        for &p in &m.decls {
            // `Decl.extern`
            let d = m.img.with(p, |o| match o.tag() {
                Ok(1) => dec.decl(o, None).map(Some),
                Ok(_) => Ok(None),
                Err(e) => Err(e),
            })?;
            externs.extend(d.map_err(|e| format!("{}: {e}", m.name))?);
        }
        let mut exports = Vec::new();
        for (d, symbol) in &self.own_attrs(i)?.exports {
            let d = self.decl(&self.owned(i, d), false);
            exports.extend(d.map(|d| (symbol.clone(), d)));
        }
        Ok((externs, exports))
    }

    /// What the attributes of module `i` say initializes its declarations.
    pub fn initializers(&self, i: usize) -> Result<FxMap<Name, Name>, String> {
        let builtin = self.own_attrs(i)?.builtin_inits.iter();
        let all = self.files.mods[i].inits.iter().chain(builtin);
        let named = all.filter(|(_, by)| !by.is_anonymous());
        Ok(named.cloned().collect())
    }

    /// The name that each declaration of module `i` has in C.
    pub fn c_names(&self, i: usize) -> Result<FxMap<String, Name>, String> {
        let m = &self.files.mods[i];
        let exports = &self.own_attrs(i)?.exports;
        let prefix = slean_base::symbol::package_prefix(m.package.as_deref());
        let in_c = |d: &Name| {
            let exported = exports.get(d).cloned();
            exported.unwrap_or_else(|| d.mangle(&prefix))
        };
        let names = m.decl_names(&mut Decoder::new())?;
        Ok(names.into_iter().map(|d| (in_c(&d), d)).collect())
    }
}

impl Env for Linked {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        if let Some(c) = self.codes.read().unwrap().get(&f) {
            return c.clone();
        }
        let code = self.new_code(f);
        // (the first of two threads that read it: a declaration has one code)
        let mut codes = self.codes.write().unwrap();
        codes.entry(f).or_insert(code).clone()
    }

    fn library(&self) -> u32 {
        self.number
    }

    fn gives(&self, scope: Scope, _: &Name) -> bool {
        scope == Scope::Library
    }

    fn module_has_native_code(&self, f: &Name) -> bool {
        match f.owner() {
            None => true,
            Some(_) => (self.shared_of(f)).is_some_and(|i| self.object(i).is_some()),
        }
    }

    /// Nothing of this process is a function of a library in memory, whatever symbols it has. That of a shared
    /// one is in the object that has its module. (One that the module declares twice is an error.)
    fn own_object(
        &self,
        f: &Name,
        _: Option<crate::code::World>,
        _: crate::native::Kind,
    ) -> Option<Option<abi::Object>> {
        f.owner()?;
        let clear = |i: &usize| matches!(self.declares_two(*i, &f.plain()), Ok(None));
        let i = self.shared_of(f).filter(clear);
        Some(i.and_then(|i| self.object(i)))
    }

    /// One symbol for each function: that of a library in memory has the id of the pair of the module and the
    /// name in it, whatever else has that name; that of a shared one is what it has there.
    fn symbol_stem(&self, f: &Name) -> String {
        match (f.owner(), self.shared_of(f)) {
            (None, _) => f.mangle("l_"),
            (_, None) => format!(
                "{}.{}",
                f.mangle(slean_base::symbol::OF_A_PACKAGE),
                intern(f)
            ),
            (_, Some(i)) => {
                let package = self.files.mods[i].package.as_deref();
                f.plain()
                    .mangle(&slean_base::symbol::package_prefix(package))
            }
        }
    }

    /// `@[export]` gives a function of a library in memory nothing: only C could call it by that name.
    fn export_name(&self, f: &Name) -> Option<String> {
        if f.owner().is_some() {
            let attrs = self.own_attrs(self.shared_of(f)?);
            let attrs = attrs.unwrap_or_else(|e| crate::interp::throw(e));
            return attrs.exports.get(&f.plain()).cloned();
        }
        let attrs = self.core_attrs(f);
        let attrs = attrs.unwrap_or_else(|e| crate::interp::throw(e));
        attrs.exports.get(f).cloned()
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        let d = f.plain();
        let is = |(of, by): &(Name, Name)| *of == d && !by.is_anonymous();
        let attrs = match f.owner().and_then(|o| self.owners.get(&o)) {
            Some(&i) => {
                let m = &self.files.mods[i];
                if m.inits.iter().any(is) {
                    return true;
                }
                self.own_attrs(i)
            }
            None => self.core_attrs(&d),
        };
        let attrs = attrs.unwrap_or_else(|e| crate::interp::throw(e));
        attrs.builtin_inits.iter().any(is)
    }

    /// (Its libraries' are initialized as they are loaded.)
    fn regular_init_fn_name(&self, _: &Name) -> Option<Name> {
        None
    }

    fn sorry_dep(&self, f: &Name) -> Option<Name> {
        self.code(intern(f)).and_then(|c| c.sorry_dep.clone())
    }

    fn main_returns_uint32(&self) -> bool {
        false
    }

    fn stock_links(&self, f: &Name) -> bool {
        match f.owner() {
            None => self.find_core(f).is_some(),
            Some(_) => JitEnv::signature(self, f).is_some_and(|d| d.c_function().is_some()),
        }
    }

    fn jit_compile(&self, code: &Code, known: &crate::interp::KnownCodes) {
        if let Some(me) = self.me.get().and_then(|w| w.upgrade()) {
            crate::jit::compile_hot(me, code, known);
        }
    }

    fn extern_boxed(&self, code: &Code) -> Option<usize> {
        let me = self.me.get().and_then(|w| w.upgrade())?;
        crate::jit::compile_extern_boxed(me, code)
    }

    fn identity(&self) -> (usize, usize) {
        let (a, b) = crate::interp::library_ctx(self.number);
        (a as usize, b as usize)
    }

    fn closure_ctx(&self) -> (Obj, Obj) {
        crate::interp::library_ctx(self.number)
    }

    /// (A closure outlives the process where it is saved: what it holds says which function it is of which
    /// build of a module.)
    fn closure_decl(&self, code: &Code) -> Obj {
        let known = self.closures.read().unwrap().get(&code.id).copied();
        let o = known.unwrap_or_else(|| {
            let mut closures = self.closures.write().unwrap();
            *closures.entry(code.id).or_insert_with(|| {
                let of = code.name.owner().and_then(|o| self.owners.get(&o));
                let of = of.map(|&i| (&self.files.mods[i].name, self.own[i].version));
                closure_object(self.number, code.id, of, &code.name) as usize
            })
        }) as Obj;
        // SAFETY: this environment's object; the closure takes a reference.
        unsafe { abi::lean_inc(o) };
        o
    }

    unsafe fn stub_code(&self, o: Obj) -> Arc<Code> {
        // SAFETY: what `closure_decl` returned (the caller's contract).
        let f = unsafe { closure_of(o) }.and_then(|(library, f)| match library == self.number {
            true => Ok(f),
            false => Err("(interpreter) a closure of another library".into()),
        });
        let f = f.unwrap_or_else(|e| crate::interp::throw(e));
        crate::interp::numbered_stub_code(self, f)
    }

    fn why_missing(&self, f: FnId) -> Option<String> {
        self.unclear.read().unwrap().get(&name_of(f)).cloned()
    }
}

impl Linked {
    /// The module of a shared library that `f` is a function of, if it is one's.
    fn shared_of(&self, f: &Name) -> Option<usize> {
        let i = *self.owners.get(&f.owner()?)?;
        self.is_shared(i).then_some(i)
    }

    /// The function `f` of the build `version` of the libraries' module `m`, or without one of Lean's own
    /// library's.
    pub fn function(&self, of: Option<(&Name, Version)>, f: &Name) -> Option<FnId> {
        match of {
            None => Some(intern_in(Scope::Library, f)),
            Some((m, version)) => {
                let i = self.place(m).filter(|i| self.own[*i].version == version)?;
                Some(intern(&self.owned(i, f)))
            }
        }
    }
}

impl Drop for Linked {
    fn drop(&mut self) {
        for &o in self.closures.get_mut().unwrap().values() {
            // SAFETY: the reference this environment has held.
            unsafe { abi::lean_dec(o as Obj) };
        }
    }
}

impl JitEnv for Linked {
    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        if let Some(d) = self.decoded.read().unwrap().get(f) {
            return d.clone();
        }
        let d = self.decl(f, true).map(Arc::new);
        self.decoded.write().unwrap().insert(f.clone(), d.clone());
        d
    }

    fn signature(&self, f: &Name) -> Option<Signature> {
        if let Some(known) = self.signatures.read().unwrap().get(f) {
            return known.clone();
        }
        let read = || {
            let (m, p) = self.find(f)?;
            let d = self.signature_at(m, p, f);
            let d = d.unwrap_or_else(|e| crate::interp::throw(e));
            let d = match d.is_extern {
                true => self.decl(f, false)?,
                false => Decl::Fdecl {
                    name: d.name,
                    params: d.params,
                    ty: d.ty,
                    body: FnBody {
                        instrs: Vec::new(),
                        term: Terminal::Unreachable,
                    },
                    info: DeclInfo::default(),
                },
            };
            Some(Signature::new(Arc::new(d), |d| self.links(d)))
        };
        let signature = read();
        let mut known = self.signatures.write().unwrap();
        known.insert(f.clone(), signature.clone());
        signature
    }

    fn id(&self, f: &Name) -> FnId {
        intern_in(Scope::Library, f)
    }
}

/// The file that the function at `p` is in, to be shown.
fn file_of(p: *const std::ffi::c_void) -> String {
    let file = abi::file_of(p).unwrap_or_default();
    file.display().to_string()
}

/// What to do about a name that two functions have.
const RENAME: &str = "Lean's compiler makes such names too: rename the function that has one";

/// `f`, and `g` where `f` is `g._boxed`.
fn with_unboxed(f: &Name) -> Vec<Name> {
    let unboxed = (f.last_str() == Some("_boxed")).then(|| f.prefix());
    std::iter::once(f.clone()).chain(unboxed).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR77: a name of a module is that module's alone, and so is its boxed version; without an
    /// owner it is the name as Lean has it.
    #[test]
    fn a_name_of_a_module_is_no_others() {
        let f = Name::from_dotted("L.f._closed_0");
        let owner = |m: &str, version| Owner::of(&Name::from_dotted(m), [version; 32]);
        let (a, b) = (owner("A", 1), owner("B", 1));
        assert!(a == owner("A", 1) && a != b && a != owner("A", 2));
        let all = [f.clone(), f.of(a), f.of(b), f.of(owner("A", 2))];
        let ids = all.clone().map(|n| crate::code::intern(&n));
        for (i, x) in all.iter().enumerate() {
            assert_eq!((name_of(ids[i]), x.plain()), (x.clone(), f.clone()));
            for (j, y) in all.iter().enumerate() {
                assert_eq!((x == y, ids[i] == ids[j]), (i == j, i == j));
            }
            // (what is made of it is the same module's)
            assert_eq!(x.str("_boxed").owner(), x.owner());
            assert_eq!(x.str("_boxed").prefix(), *x);
            assert_eq!(x.to_string(), f.to_string());
        }
        // The use of one by Lean's library or by anything else is the one function.
        assert_eq!(intern_in(Scope::Library, &all[1]), ids[1]);
        assert_ne!(intern_in(Scope::Library, &f), ids[0]);
    }

    /// spec 015 FR77: a module's code is read from the two files that Lake names, wherever they are: in its artifact
    /// cache each is called after the hash of its contents, and one with other contents is refused.
    #[test]
    fn a_modules_code_is_read_where_lakes_cache_has_it() {
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let lib = sysroot.join("lib/lean/Init");
        let d = std::env::temp_dir().join(format!("slean-ir-cached-code-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let file = |m: &str, x: &str| lib.join(format!("{m}.{x}"));
        let kept = |x: &str| {
            let bytes = std::fs::read(file("Prelude", x)).unwrap();
            let hash = slean_pack::records::lake_hash(&bytes);
            let at = d.join(format!("{hash:016x}.{x}"));
            std::fs::write(&at, bytes).unwrap();
            at
        };
        let data = ["olean", "olean.server", "olean.private"].map(|x| file("Prelude", x));
        let read = |ir: &[PathBuf]| {
            let files = (data.to_vec(), ir.to_vec());
            let m = ModuleAt::new(Name::from_dotted("Init.Prelude"), None, files, None)?;
            read_module(&m).map(|(_, declares, _)| declares)
        };
        let (parts, cached) = (["ir.sig", "ir"], ["ir.sig", "ir"].map(kept));
        let declares = read(&parts.map(|x| file("Prelude", x))).unwrap();
        assert!(!declares.is_empty() && read(&cached).unwrap() == declares);
        for (at, x) in cached.iter().zip(parts) {
            let its = std::fs::read(at).unwrap();
            std::fs::copy(file("Core", x), at).unwrap();
            let e = read(&cached).unwrap_err();
            assert!(e.contains("not what Lake put there"), "{e}");
            std::fs::write(at, its).unwrap();
        }
        assert!(read(&cached).unwrap() == declares);
        std::fs::remove_dir_all(&d).unwrap();
    }
}
