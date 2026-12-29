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
use crate::code::compile_in;
use crate::decode::DeclSig;
use crate::init_order::{self, Init};
use crate::jit::JitEnv;
use crate::library::{Failed, ModuleAt, Steps, Version, closure_object, closure_of};
use crate::meant::{self, Had, Meant, Modules, Named, RENAME, with_unboxed};
use crate::name::{IrPhases, LEANS, Owner};
use crate::types::{Callable as _, DeclInfo, FnBody, Signature, Terminal};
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
    /// What each module has of others, and the functions that it names where others take names from it, once asked for
    /// ([`Modules`]).
    had: RwLock<FxMap<Name, Arc<Had>>>,
    named: RwLock<FxMap<Name, Arc<Named>>>,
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
    /// spec 031 FR18: of each module of the libraries, why the C code isn't there that it needs, or ""
    /// ([`crate::library::LoadList::lacks`]).
    pub(crate) lacks: Vec<Arc<str>>,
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
            None => open_olean(olean).map_err(e)?,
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
    let (module, hashes) = Module::read(m.name.clone(), None, img, olean, &mut Decoder::new())?;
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
            had: Default::default(),
            named: Default::default(),
            no_attrs: Attrs::default(),
            core_modules: Default::default(),
            unclear: Default::default(),
            closures: Default::default(),
            codes: Default::default(),
            decoded: Default::default(),
            me: OnceLock::new(),
            signatures: Default::default(),
            decoders: Vec::new(),
            lacks: Vec::new(),
        };
        let mut read = slean_base::desks::each(modules.len(), |i| read_module(&modules[i]));
        for ((m, shared), read) in modules.iter().zip(shared).zip(read.drain(..)) {
            let (module, hashes, identity) = read?;
            linked.files.push(module, hashes);
            let owner = Owner::of(&m.name, identity);
            linked.places.insert(m.name.clone(), linked.own.len());
            linked.owners.insert(owner, linked.own.len());
            linked.own.push(Own {
                owner,
                version: m.version,
                shared: shared.clone(),
                object: OnceLock::new(),
                attrs: OnceLock::new(),
            });
        }
        if !dirs.is_empty() {
            linked.add_core(dirs)?;
        }
        let decoders = linked.files.mods.iter().map(|_| Default::default());
        linked.decoders = decoders.collect();
        Ok(linked)
    }

    /// Lean's own library, for the code of a library: the pack of a toolchain that holds it whole, as
    /// one module, whose declarations are found by their names (nothing read of the others); else the
    /// modules the library's import, or all of them where there is no library. Every import is one of them, or in the
    /// library. (A toolchain whose library somebody changed has files beside the pack, which stand for the pack's modules
    /// of those names, as wherever modules are read.)
    fn add_core(&mut self, dirs: &[PathBuf]) -> Result<(), String> {
        let prelude = Name::from(name!("Init.Prelude"));
        let changed = || {
            dirs.iter()
                .any(|dir| LEANS.iter().any(|root| has_files(&dir.join(root.text()))))
        };
        let whole = match find(dirs, &prelude)?.and_then(|place| place.data) {
            Some(Found::Held(Held::Package(pack, _))) if !changed() => Some(PackSrc::open(&pack)?),
            _ => None,
        };
        let mut seen: FxSet<Name> = self.places.keys().cloned().collect();
        if self.own.is_empty() && whole.is_none() {
            for root in LEANS.map(Name::from) {
                if FileEnv::has_module(dirs, &root) {
                    self.files.load_module(&root, dirs)?;
                }
            }
        }
        for i in 0..self.own.len() {
            for (import, _) in self.files.mods[i].imports.clone() {
                match &whole {
                    None => self.files.load_module(&import, dirs)?,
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
            let core = Module {
                name: Name::from(name!("Init")),
                dir: None,
                img: Src::Pack(src.clone(), WHOLE),
                olean: Olean::Pack(src, WHOLE),
                package: None,
                is_module_ir: true,
                imports: Vec::new(),
                inits: Vec::new(),
                decls: Vec::new(),
                attrs: OnceLock::new(),
                named_as_made: OnceLock::new(),
            };
            self.files.push(core, Vec::new());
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
            let is = |o: &abi::Object| {
                o.runs(&init) && self.own[i].shared.iter().any(|file| o.is_of(file))
            };
            abi::Object::libraries().into_iter().find(is)
        });
        object.clone()
    }

    /// Why the code of the shared libraries is not what their modules say, if so: one of their functions has the name in C
    /// of another one, which other code calls. (spec 003 FR25: with shared libraries alone, the importing file runs the
    /// definitions then. Libraries in memory and the shared ones have to have the same constants.)
    pub fn wrong_in_c(&self) -> Result<Option<String>, String> {
        let shared: Vec<usize> = (0..self.own.len()).filter(|i| self.is_shared(*i)).collect();
        if shared.is_empty() {
            return Ok(None);
        }
        // spec 015 FR92: two functions of one name of one module are one in C, and what its code does with the other is
        // done with that one.
        for (f, by) in self.files.declared_twice()? {
            let of_one = by.windows(2).filter(|two| two[0] == two[1]);
            for i in of_one.filter_map(|two| self.place(&two[0])) {
                if self.is_shared(i)
                    && let Some(why) = self.declares_two(i, &f)?
                {
                    return Ok(Some(why));
                }
            }
        }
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
        // What one library calls of another is the first function of that name that the process has, whoever brought it. What a
        // library has itself, it calls: `leanc` links with `-Bsymbolic`.
        let libraries = abi::Object::libraries();
        let is_one = |c: &str| {
            let is_users = c.starts_with(slean_base::symbol::OF_A_PACKAGE) || exports.contains(c);
            is_users || abi::may_be_leans(c)
        };
        let mut names: Vec<(usize, FxMap<String, Name>)> = Vec::new();
        for library in &libraries {
            let gets = library.gets(is_one).ok_or_else(|| {
                format!("{}: nothing says what it calls", library.file().display())
            })?;
            let is_in = |j: &usize| self.own[*j].shared.iter().any(|of| library.is_of(of));
            let modules: Vec<usize> = shared.iter().copied().filter(is_in).collect();
            for (c, got) in gets {
                // (most often one of them has it, and it is that one's: a package's. Without a package it may be one of Lean's)
                let its: Vec<_> = objects
                    .iter()
                    .map(|o| o.symbol(&c))
                    .filter(|p| !p.is_null())
                    .collect();
                let may_be_leans = abi::may_be_leans(&c) && !modules.is_empty();
                if its.len() < 2 && its.iter().all(|p| Some(*p) == got) && !may_be_leans {
                    continue;
                }
                if names.is_empty() {
                    let of = |&i: &usize| Ok::<_, String>((i, self.c_names(i)?));
                    names = shared.iter().map(of).collect::<Result<_, _>>()?;
                }
                let mut is_theirs = false;
                for (i, f) in names.iter().filter_map(|(i, of)| Some((*i, of.get(&c)?))) {
                    is_theirs = true;
                    // (an extern's function, and what C code calls, is whichever the process has)
                    let m = &self.files.mods[i].name;
                    let mut means = false;
                    for &j in &modules {
                        let by = &self.files.mods[j].name;
                        means = means || meant::can_mean(self, by, m, f)?;
                    }
                    if means && self.object(i).is_some_and(|o| Some(o.symbol(&c)) != got) {
                        return Ok(Some(format!(
                            "{} calls `{f}` of the module `{m}` by its name in C, `{c}`, and gets the function that {} \
                             has under that name: give one of them another name",
                            library.file().display(),
                            file_that_has(got)
                        )));
                    }
                }
                // (Lean's is slean's program's, or was given its name: `crate::jit::plugin`)
                if !is_theirs
                    && may_be_leans
                    && got.is_none_or(|got| !got.is_null() && !abi::is_leans(got))
                    && let Some(f) = crate::jit::plugin::leans(&c)?
                    && self.any_names(&modules, &f)?
                {
                    return Ok(Some(format!(
                        "{} gets what {} has under the name `{c}` where it means Lean's `{f}`, which has that name in C: give \
                         that another name",
                        library.file().display(),
                        file_that_has(got)
                    )));
                }
            }
        }
        Ok(None)
    }

    /// Whether a function or constant of one of these modules has `f` in its body, or what `f` is the boxed version of.
    fn any_names(&self, modules: &[usize], f: &Name) -> Result<bool, String> {
        let boxed = (f.last_str() == Some("_boxed")).then(|| f.prefix());
        let is_it = |g: Name| g == *f || boxed.as_ref() == Some(&g);
        let mut named = Vec::new();
        for m in modules.iter().map(|&i| &self.files.mods[i]) {
            let mut dec = Decoder::new();
            for &p in &m.decls {
                let d = m.img.with(p, |o| dec.decl(o, None))?;
                if let Decl::Fdecl { body, .. } = d.map_err(|e| format!("{}: {e}", m.name))? {
                    body.callees(&mut named);
                }
                if named.drain(..).any(is_it) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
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
            .map_or(std::ptr::null_mut(), |o| o.code(&init));
        if f.is_null() {
            let m = &self.files.mods[i].name;
            return Err(format!("the shared library of the module `{m}` is not loaded").into());
        }
        // SAFETY: a module's initializer.
        unsafe { abi::initialize(f) }.map_err(Failed::Io)
    }

    /// The name here of the function `f` that module `i` declares.
    pub fn owned(&self, i: usize, f: &Name) -> Name {
        f.of(self.own[i].owner)
    }

    /// Whether module `i` is one of the module system, and its imports, each with its flags `importAll`, `isExported` and `isMeta`.
    pub fn header(&self, i: usize) -> (bool, &[(Name, [bool; 3])]) {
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
        self.core_attrs_at(src, row)
    }

    /// The attributes of the module at `row` of the pack `src` that holds Lean's own library whole.
    fn core_attrs_at(&self, src: &Arc<PackSrc>, row: u32) -> Result<&Attrs, String> {
        let of = self.core_attrs.get(row as usize);
        let of = of.ok_or("a module's row past the last")?;
        let attrs = of.get_or_init(|| core_attrs_of(src, row));
        attrs.as_ref().map_err(Clone::clone)
    }

    /// The definition of Lean's own library that is exported under the name `c`. (It reads the attributes of all its modules.)
    pub fn exported_as(&self, c: &str) -> Result<Option<Name>, String> {
        let of = |attrs: &Attrs| {
            let its = attrs.exports.iter().find(|(_, name)| *name == c);
            its.map(|(f, _)| f.clone())
        };
        for m in &self.files.mods[self.own.len()..] {
            let found = match &m.olean {
                Olean::Pack(src, WHOLE) => {
                    let mut rows = (0..self.core_attrs.len()).map(|row| row as u32);
                    let its = rows.find_map(|row| self.core_attrs_at(src, row).map(of).transpose());
                    its.transpose()?
                }
                _ => of(m.attrs()?),
            };
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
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
                .map(|m| initializes(m))
                .transpose();
        };
        let Some(row) = src.module_row(m) else {
            return Ok(None);
        };
        let (img, olean) = (Src::Pack(src.clone(), row), Olean::Pack(src.clone(), row));
        let (module, _) = Module::read(m.clone(), None, img, olean, &mut Decoder::new())?;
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
        if !f.is_a_builds() {
            return self.find_core(f);
        }
        let i = *self.owners.get(&f.owner()?)?;
        let f = f.plain();
        self.files.declared(&f).filter(|(m, _)| *m == i).last()
    }

    /// The imports of the module `m`, of the libraries or of Lean's own library.
    fn imports_of(&self, m: &Name) -> Result<Vec<(Name, [bool; 3])>, String> {
        let read = |img: &Src| img.with_md(|md| md.imports(&mut Decoder::new()));
        let mods = &self.files.mods;
        let core = mods.get(self.own.len()).map(|m| &**m);
        let imports = match (self.place(m), core) {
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
                            .with_md(|md| md.entries(CodeExt::Functions))?;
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
                if let Some(of) = f.made_for() {
                    return Ok(Some(two(&f, &of, m, m)));
                }
                return Ok(Some(format!(
                    "cannot tell which function `{f}` is: the precompiled module `{m}` has two of that name. \
                     {RENAME}"
                )));
            }
        }
        Ok(None)
    }

    /// spec 015 FR78: the function that module `i` calls by the name `f`, or partially applies (`closed_over`)
    /// ([`meant::meant`]). An error where nothing says which it is.
    pub fn meant(&self, i: usize, f: &Name, closed_over: bool) -> Result<Name, String> {
        self.told(i, f, meant::meant(self, i, f, closed_over)?)
    }

    /// The function that module `i` names as `f` in an `[init]` attribute ([`meant::written`]).
    pub fn named(&self, i: usize, f: &Name) -> Result<Name, String> {
        self.told(i, f, meant::written(self, i, f)?)
    }

    /// The function `f` that module `i` means, where `meant` says which.
    fn told(&self, i: usize, f: &Name, meant: Meant<usize>) -> Result<Name, String> {
        match meant {
            Meant::Nobody => Err(format!("(interpreter) unknown declaration '{f}'")),
            Meant::One(m) if m == self.own.len() => Ok(f.clone()),
            Meant::One(m) => Ok(self.owned(m, f)),
            Meant::Several(of) => {
                if let Some(two) = self.two_of(f, &of)? {
                    return Err(two);
                }
                let m = &self.files.mods[i].name;
                Err(meant::why_unclear("precompiled module", m, f, &of))
            }
        }
    }

    /// spec 015 FR92: what is said of the name `f`, which may be each of the functions `all`, with their modules, where Lean's
    /// compiler made one of them for another function and a module declares one.
    fn two_of(&self, f: &Name, all: &[(Name, Name)]) -> Result<Option<String>, String> {
        let Some(of) = f.made_for() else {
            return Ok(None);
        };
        let mut makers = Vec::new();
        for m in self.having(&of) {
            makers.extend(self.name_of(m, &of)?);
        }
        let is_maker = |(m, _): &&(Name, Name)| makers.contains(m);
        let made = all.iter().find(is_maker);
        let declares = all.iter().find(|one| !is_maker(one));
        Ok(declares.zip(made).map(|(d, m)| two(f, &of, &d.0, &m.0)))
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
        if body {
            d = d.as_in_c(&|c| self.files.constructor(c));
        }
        if !body || !f.is_a_builds() {
            return Some(d);
        }
        if let Some(why) = self.declares_two(m, &f.plain()).unwrap_or_else(Some) {
            return Some(self.refused(m, &d, why));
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
        d.map_callees(&|g, closed_over| {
            self.meant(m, g, closed_over)
                .unwrap_or_else(|why| self.no_function(m, g, why))
        });
        Some(d)
    }

    /// `d`, of module `i`, as a function that only says why it cannot run.
    fn refused(&self, i: usize, d: &Decl, why: String) -> Decl {
        Decl::calling(d.name().clone(), d, self.no_function(i, d.name(), why))
    }

    /// The name of no function, for `f` in the code of module `i`: a call of it is the error `why`.
    fn no_function(&self, i: usize, f: &Name, why: String) -> Name {
        let f = f.of(Owner::Unclear(intern(&self.files.mods[i].name)));
        self.unclear.write().unwrap().insert(f.clone(), why);
        f
    }

    /// The code of `f` ([`Env::code`]), which was not asked for yet.
    fn new_code(&self, f: FnId) -> Option<Arc<Code>> {
        let name = name_of(f);
        if matches!(name.owner(), Some(Owner::Unclear(_))) {
            return None;
        }
        // spec 015 FR74: a function of Lean's own library is one, whoever names it. Its code has its name alone, as the
        // code of the library has it.
        let name = match name.owner() {
            None => return self.code(intern(&name.of(Owner::Library))),
            Some(Owner::Library) => &name.plain(),
            Some(_) => name,
        };
        let (m, p) = self.find(name)?;
        let code = self.lazy_code(name, m, p).transpose().unwrap_or_else(|| {
            let d = self.decl(name, true);
            let d = d.ok_or_else(|| format!("no function {name}"))?;
            compile_in(Some(Owner::Library), &d)
        });
        let mut code = code.unwrap_or_else(|e| crate::interp::throw(e));
        if name.is_a_builds() {
            code.library = self.number;
        }
        Some(Arc::new(code))
    }

    /// Whether stock Lean links the C function that `d` names: of a function of Lean's library, and of a package's
    /// extern that slean runs without the package's C.
    fn links(&self, d: &Decl) -> bool {
        match d.name().is_a_builds() {
            false => self.find_core(d.name()).is_some(),
            true => crate::c_types::links(d),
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
        if f.is_a_builds() && (self.is_shared(m) || self.declares_two(m, &f.plain())?.is_some()) {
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
            crate::code::compile_body(&d.ok_or("no such function")?, Some(Owner::Library))
        };
        Code::lazy(signature, 0, Some(Owner::Library), Box::new(body)).map(Some)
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
            let of_package = |d: &Decl| crate::types::Callable::name(d).is_a_builds();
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

    fn lacks_code(&self, f: &Name) -> Option<String> {
        let m = &self.files.module_of(f)?.name;
        let why = self.lacks.get(self.place(m)?)?;
        (!why.is_empty()).then(|| format!("can't call `{f}`: {why}"))
    }

    fn gives(&self, owner: Owner, _: &Name) -> bool {
        owner == Owner::Library
    }

    fn module_has_native_code(&self, f: &Name) -> bool {
        match f.is_a_builds() {
            false => true,
            true => (self.shared_of(f)).is_some_and(|i| self.object(i).is_some()),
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
        if !f.is_a_builds() {
            return None;
        }
        let clear = |i: &usize| matches!(self.declares_two(*i, &f.plain()), Ok(None));
        let i = self.shared_of(f).filter(clear);
        Some(i.and_then(|i| self.object(i)))
    }

    /// One symbol for each function: that of a library in memory has the id of the pair of the module and the
    /// name in it, whatever else has that name; that of a shared one is what it has there.
    fn symbol_stem(&self, f: &Name) -> String {
        match (f.is_a_builds(), self.shared_of(f)) {
            (false, _) => f.mangle("l_"),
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
        if f.is_a_builds() {
            let attrs = self.own_attrs(self.shared_of(f)?);
            let attrs = attrs.unwrap_or_else(|e| crate::interp::throw(e));
            return attrs.exports.get(&f.plain()).cloned();
        }
        let attrs = self.core_attrs(f);
        let attrs = attrs.unwrap_or_else(|e| crate::interp::throw(e));
        attrs.exports.get(&f.plain()).cloned()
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
        match f.is_a_builds() {
            false => self.find_core(f).is_some(),
            true => JitEnv::signature(self, f).is_some_and(|d| d.c_function().is_some()),
        }
    }

    fn jit_compile(&self, code: &Code, known: &crate::interp::KnownCodes) {
        if let Some(me) = self.me.get().and_then(|w| w.upgrade()) {
            crate::jit::compile_hot(me, code, known);
        }
    }

    fn is_fixed(&self, code: &Code, most: u64) -> Option<bool> {
        crate::fixed::is_fixed_within(self, code, most)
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
        self.unclear.read().unwrap().get(name_of(f)).cloned()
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
            None => Some(intern(&f.of(Owner::Library))),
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
        intern(&f.used_by(Some(Owner::Library)))
    }
}

/// The file that the function at `p` is in, to be shown.
fn file_of(p: *const std::ffi::c_void) -> String {
    let file = abi::file_of(p).unwrap_or_default();
    file.display().to_string()
}

/// spec 015 FR92: what is said of two functions `f`, one of the module `declares` and one that Lean's compiler made for `of` in
/// `made`.
fn two(f: &Name, of: &Name, declares: &Name, made: &Name) -> String {
    let two = slean_base::compilers_names::Two {
        f: f.to_string(),
        of: of.to_string(),
        declares: declares.to_string(),
        made: made.to_string(),
    };
    two.to_string()
}

/// The file that a library's code gets something from by a name in C, to be shown ([`abi::Object::gets`]).
fn file_that_has(got: abi::Got) -> String {
    got.map_or_else(
        || {
            "another library, for all that is known (C code has opened that one before `lean`),"
                .into()
        },
        |got| file_of(got),
    )
}

/// Its modules, by their places: the libraries', and Lean's own library as the one after them.
impl Modules for Linked {
    type Module = usize;

    fn having(&self, f: &Name) -> Vec<usize> {
        let lean = self.own.len();
        let of = self.files.declared(f).map(|(m, _)| m);
        let mut all: Vec<usize> = of.filter(|m| *m < lean).collect();
        all.dedup();
        all.extend(self.find_core(f).map(|_| lean));
        all
    }

    fn has_boxed(&self, m: usize, f: &Name) -> Result<bool, String> {
        let f = match m == self.own.len() {
            true => f.clone(),
            false => self.owned(m, f),
        };
        let d = self
            .decl(&f, false)
            .ok_or_else(|| format!("no function {f}"))?;
        Ok(crate::types::has_boxed_version(
            d.params(),
            d.result_type(),
            d.ext(),
        ))
    }

    fn name_of(&self, m: usize, f: &Name) -> Result<Option<Name>, String> {
        match m == self.own.len() {
            true => self.core_module(f),
            false => Ok(Some(self.files.mods[m].name.clone())),
        }
    }

    fn had_by(&self, m: &Name) -> Result<Arc<Had>, String> {
        if let Some(known) = self.had.read().unwrap().get(m) {
            return Ok(known.clone());
        }
        let every = self
            .place(m)
            .is_some_and(|i| !self.files.mods[i].is_module_ir);
        let had = meant::had(m, every, &mut |m| self.imports_of(m).map(Some))?;
        let had = Arc::new(had);
        self.had.write().unwrap().insert(m.clone(), had.clone());
        Ok(had)
    }

    fn named_by(&self, m: &Name) -> Result<Arc<Named>, String> {
        if let Some(known) = self.named.read().unwrap().get(m) {
            return Ok(known.clone());
        }
        let lean = self.files.mods.get(self.own.len());
        let named = match (self.place(m), lean.map(|of| &of.olean)) {
            (None, Some(Olean::Pack(src, WHOLE))) => {
                let row = src.module_row(m).ok_or("it is not there")?;
                let part = src.olean_part(row).ok_or("a module without its data")?;
                let (tt, values) = src.views()?;
                let r = Ref::Value(part.entries);
                named_in(&Md::Pack(PackObj { src, tt, values, r }, part)).map(|data| Named {
                    data,
                    ..Named::default()
                })
            }
            (place, _) => {
                let of = place.or_else(|| self.files.mods.iter().position(|of| of.name == *m));
                self.files.mods[of.ok_or("it is not there")?].named()
            }
        };
        let named = Arc::new(named.map_err(|e| format!("{m}: {e}"))?);
        self.named.write().unwrap().insert(m.clone(), named.clone());
        Ok(named)
    }

    fn is_leans_own(&self, m: &Name) -> bool {
        self.place(m).is_none()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR77: a name of a module is that module's alone, and so is its boxed version; without an
    /// owner it is the name as Lean has it.
    #[test]
    fn a_name_of_a_module_is_no_others() {
        let owner = |m: &str, version| Owner::of(&Name::from_dotted(m), [version; 32]);
        let (a, b) = (owner("A", 1), owner("B", 1));
        assert!(a == owner("A", 1) && a != b && a != owner("A", 2));
        // (a metaprogram can declare a function without a name)
        for f in [Name::from_dotted("L.f._closed_0"), Name::anonymous()] {
            let all = [f.clone(), f.of(a), f.of(b), f.of(owner("A", 2))];
            let ids = all.clone().map(|n| crate::code::intern(&n));
            for (i, x) in all.iter().enumerate() {
                assert_eq!((name_of(ids[i]), x.plain()), (x, f.clone()));
                for (j, y) in all.iter().enumerate() {
                    assert_eq!((x == y, ids[i] == ids[j]), (i == j, i == j));
                }
                // (what is made of it is the same module's)
                assert_eq!(x.str("_boxed").owner(), x.owner());
                assert_eq!(x.str("_boxed").prefix(), *x);
                assert_eq!(x.to_string(), f.to_string());
            }
            // The use of one by Lean's library or by anything else is the one function.
            let by_library = |n: &Name| crate::code::intern(&n.used_by(Some(Owner::Library)));
            assert_eq!(by_library(&all[1]), ids[1]);
            assert_ne!(by_library(&f), ids[0]);
        }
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
