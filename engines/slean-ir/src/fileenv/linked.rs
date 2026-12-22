//! spec 015 FR77: the environment of the libraries a run loads ([`crate::library`]): their modules, read
//! from the files Lake names, over Lean's own library. A name in the code of a module is the function
//! that the module's native code was linked to: what the importing file, another library or another
//! module of the library declares under that name is nothing to it.

use super::*;
use crate::code::{Scope, compile_in, intern_in, scoped};
use crate::init_order::{Init, Places, entry_place};
use crate::library::{ModuleAt, Steps};
use slean_base::sync::Mutex;

/// What makes a [`FileEnv`] a loaded library's.
#[derive(Default)]
pub(super) struct Linked {
    /// Which of the process's it is ([`crate::library::Library::number`]).
    pub number: u32,
    /// How many of the modules are its own, and the place of each: Lean's come after them.
    own: usize,
    places: FxMap<Name, usize>,
    /// Which of its own have their code in a shared library.
    shared: Vec<bool>,
    /// The library of each of its own.
    of: Vec<usize>,
    /// The directories Lean's library is in.
    dirs: Vec<PathBuf>,
    /// Lean's modules one by one, with their places, once a name of theirs is another function's too.
    core: OnceLock<Result<(FileEnv, FxMap<Name, usize>), String>>,
    /// The attributes in the data of Lean's modules in the pack that holds them whole, by their rows, as
    /// a constant of one is asked about ([`FileEnv::core_attrs`]).
    core_attrs: Vec<OnceLock<Result<Attrs, String>>>,
    no_attrs: Attrs,
    /// The functions of its own that `@[export]` gives each C name, with their modules, once an
    /// `@[extern]` asks.
    exports: OnceLock<FxMap<String, Vec<(usize, Name)>>>,
    /// For each of its own modules, those it imports, itself or through others, a bit for each
    /// ([`FileEnv::reaches`]).
    imported: OnceLock<Vec<Vec<u64>>>,
    /// What the modules asked about imported ([`FileEnv::saw`]).
    saw: Mutex<FxMap<usize, Arc<Vec<(Name, Seen)>>>>,
}

/// The row that stands for all the modules of a pack ([`FileEnv::add_core`]).
pub(super) const WHOLE: u32 = u32::MAX;

/// The component that says whose function a name is ([`FileEnv::linked`]): no name of Lean's has it.
const LINKED: &str = "\0";

/// The function `f` of module `i` of a library, or of Lean's own, where the name is another's too. It
/// goes before a last `_boxed`, which is `f`'s boxed version's.
fn link(f: &Name, i: Option<usize>) -> Name {
    let mut comps = f.comps().to_vec();
    let boxed = (f.last_str() == Some("_boxed")).then(|| comps.pop());
    comps.push(Comp::Str(LINKED.into()));
    comps.push(Comp::Num(i.map_or(0, |i| i as u64 + 1)));
    comps.extend(boxed.flatten());
    Name::from_comps(comps)
}

/// The name [`link`] made one from, and whose it is.
fn linked_to(f: &Name) -> Option<(Name, Option<usize>)> {
    let comps = f.comps();
    let is_mark = |c: &Comp| matches!(c, Comp::Str(s) if &**s == LINKED);
    let at = comps.iter().position(is_mark)?;
    let Some(Comp::Num(i)) = comps.get(at + 1) else {
        return None;
    };
    let name = Name::from_comps([&comps[..at], &comps[at + 2..]].concat());
    Some((name, (*i as usize).checked_sub(1)))
}

/// `f`'s name in its module.
pub(super) fn plain(f: &Name) -> Name {
    linked_to(f).map_or_else(|| f.clone(), |(f, _)| f)
}

/// How an environment has a module (`Lean.ImportedModule`'s flags): with its data, all of it or what it
/// exports, and with its IR and that of all it imports.
#[derive(Clone, Copy, Default, PartialEq)]
struct Seen {
    data: bool,
    all: bool,
    ir_trans: bool,
    ir: bool,
}

/// An import as a module's data lists it.
struct Listed {
    module: Name,
    all: bool,
    exported: bool,
    meta: bool,
}

/// The walk of `Lean.importModulesCore` over the imports of one module of a library.
struct Walk<'a> {
    env: &'a FileEnv,
    /// Whether the module is outside the module system: it has everything of every module.
    everything: bool,
    seen: FxMap<Name, Seen>,
    /// The modules in the order the environment lists them, each after its imports.
    order: Vec<Name>,
}

impl Walk<'_> {
    fn go(&mut self, m: &Module, of: Seen) -> Result<(), String> {
        for import in m.listed()? {
            let data = of.data && (import.exported || of.all);
            let all = self.everything || of.all && import.all;
            let ir_trans = of.ir_trans || data && import.meta;
            let ir = ir_trans || all;
            if !data && !ir {
                continue;
            }
            let (_, module) = self.env.module(&import.module)?;
            let now = Seen {
                data,
                all,
                ir_trans,
                ir,
            };
            let known = self.seen.get(&import.module).copied();
            let was = known.unwrap_or_default();
            let bumped = Seen {
                data: data || was.data,
                all: all || was.all,
                ir_trans: ir_trans || was.ir_trans,
                ir: ir || was.ir,
            };
            if known == Some(bumped) {
                continue;
            }
            self.seen.insert(import.module.clone(), bumped);
            self.go(module, now)?;
            if known.is_none() {
                self.order.push(import.module);
            }
        }
        Ok(())
    }
}

impl Module {
    /// Its imports, by its data.
    fn listed(&self) -> Result<Vec<Listed>, String> {
        let mut dec = Decoder::new();
        self.img.with_md(|md| {
            let mut import = |module: AnyObj<'_>, all, exported, meta| {
                let module = dec.name(module).map_err(|e| e.to_string())?;
                Ok(Listed {
                    module,
                    all,
                    exported,
                    meta,
                })
            };
            match md {
                Md::File(img, md) => (md.imports.iter())
                    .map(|i| {
                        let module = AnyObj::File(FileObj { img, ptr: i.module });
                        import(module, i.import_all, i.is_exported, i.is_meta)
                    })
                    .collect(),
                Md::Pack(o, part) => {
                    let r = Ref::Value(part.imports);
                    let imports = PackObj { r, ..o }.array().map_err(|e| e.to_string())?;
                    (imports.into_iter())
                        .map(|i| {
                            // `Import`: the module, then `importAll`, `isExported`, `isMeta`.
                            let flag = |k: usize| i.ctor_u8(8 + k).map(|b| b != 0);
                            let e = |e: crate::decode::DecodeError| e.to_string();
                            import(
                                AnyObj::Pack(i.field(0).map_err(e)?),
                                flag(0).map_err(e)?,
                                flag(1).map_err(e)?,
                                flag(2).map_err(e)?,
                            )
                        })
                        .collect()
                }
            }
        })
    }

    /// Whether an environment that has the module as `how` gives it the name `f`
    /// (`Environment.const2ModIdx`): one of the constants of its data, or of the names it lists beside
    /// them, those of its functions that are no constants (all of them, where its IR is read).
    fn shows(&self, f: &Name, how: Seen) -> Result<bool, String> {
        let of_ir = how.ir && self.is_module_ir;
        if of_ir && self.declares(f) {
            return Ok(true);
        }
        let listed = self.with_olean(how.all, |md| {
            let (constant, other) = md.names(f)?;
            Ok(how.data && constant || !of_ir && other)
        })?;
        Ok(listed.unwrap_or(false))
    }

    /// Whether it has an IR declaration named `f`.
    fn declares(&self, f: &Name) -> bool {
        let is = |o: AnyObj<'_>| o.field(0).is_ok_and(|n| name_obj_is(n, f));
        self.decls
            .iter()
            .any(|&at| self.img.with(at, is) == Ok(true))
    }

    /// Where the module's declarations start in its source (`Lean.declRangeExt`).
    pub(super) fn starts(&self) -> Result<Places, String> {
        let mut dec = Decoder::new();
        let read = self.with_olean(true, |md| {
            let entries = md.entries("Lean.declRangeExt")?.into_iter();
            let mut place = |o: AnyObj<'_>| entry_place(o, &mut dec).map_err(|e| e.to_string());
            entries.map(|at| md.obj(at, &mut place)?).collect()
        })?;
        Ok(read.unwrap_or_default())
    }
}

impl FileEnv {
    /// spec 015 FR77: the environment of the libraries `number`: the modules `modules`, each of the
    /// library `of` says, read from the files they name, and Lean's own library, found under `dirs` (the
    /// modules alone without any).
    pub(crate) fn open_library(
        number: u32,
        modules: &[ModuleAt],
        of: Vec<usize>,
        dirs: &[PathBuf],
    ) -> Result<FileEnv, String> {
        let mut env = FileEnv::empty();
        let mut linked = Linked {
            number,
            own: modules.len(),
            shared: modules.iter().map(|m| m.shared).collect(),
            of,
            dirs: dirs.to_vec(),
            ..Linked::default()
        };
        let mut dec = Decoder::new();
        for m in modules {
            let e = |e: String| format!("{}: {e}", m.name);
            let (img, olean) = if m.is_held() {
                let src = match env.packs.get(&m.file) {
                    Some(src) => src.clone(),
                    None => {
                        let src = PackSrc::open(&m.file).map_err(e)?;
                        env.packs.insert(m.file.clone(), src.clone());
                        src
                    }
                };
                let row = (src.module_row(&m.name))
                    .ok_or_else(|| e(format!("not in {}", m.file.display())))?;
                (Src::Pack(src.clone(), row), Olean::Pack(src, row))
            } else if let Some(ir) = &m.ir {
                let img = open_ir_shared(ir, &mut env.files).map_err(e)?;
                (Src::Image(img), Olean::Path(m.file.clone()))
            } else {
                let file = &m.file;
                let open = || Image::open_chain(&[file]).map_err(err(file));
                let img =
                    shared_image(std::slice::from_ref(file), &mut env.files, open).map_err(e)?;
                (Src::Image(img), Olean::Path(file.clone()))
            };
            linked.places.insert(m.name.clone(), env.mods.len());
            env.add_module(m.name.clone(), img, olean, &mut dec)?;
        }
        if !dirs.is_empty() {
            env.add_core(&mut linked, &mut dec)?;
        }
        env.library = Some(Box::new(linked));
        env.by_hash.sort_unstable();
        Ok(env)
    }

    /// Lean's own library, for the code of a library: the pack of a toolchain that holds it whole, as
    /// one module, whose declarations are found by their names (nothing read of the others); else the
    /// modules the library's import. Every import is one of them, or in the library.
    fn add_core(&mut self, library: &mut Linked, dec: &mut Decoder) -> Result<(), String> {
        let prelude = Name::from_dotted("Init.Prelude");
        let held = held_by_pack(&library.dirs, &prelude, &mut |p| PackSrc::open(p).ok());
        let whole = held.filter(|(src, _)| src.module_count() > 1);
        let mut seen: FxSet<Name> = library.places.keys().cloned().collect();
        for i in 0..library.own {
            for (import, _) in self.mods[i].imports.clone() {
                match &whole {
                    None => self.load_module(&import, &library.dirs, &mut seen, dec)?,
                    Some((src, _)) => {
                        if seen.insert(import.clone()) && src.module_row(&import).is_none() {
                            let m = &self.mods[i].name;
                            return Err(format!(
                                "{m} imports {import}, which is not among the modules to load"
                            ));
                        }
                    }
                }
            }
        }
        if let Some((src, _)) = whole {
            let rows = 0..src.module_count();
            library.core_attrs = rows.map(|_| OnceLock::new()).collect();
            self.mods.push(Module {
                name: Name::from_dotted("Init"),
                img: Src::Pack(src.clone(), WHOLE),
                olean: Olean::Pack(src, WHOLE),
                package: None,
                is_module_ir: true,
                imports: Vec::new(),
                inits: Vec::new(),
                decls: Vec::new(),
                attrs: OnceLock::new(),
                kernel: OnceLock::new(),
            });
        }
        Ok(())
    }

    /// The attributes in the data of the module, among those of Lean's that the pack `src` holds, that
    /// declares the constant `f`. (All 2,400 modules' take 80 ms.)
    pub(super) fn core_attrs(&self, src: &PackSrc, f: &Name) -> Result<&Attrs, String> {
        let library = self.library.as_ref().ok_or("no library's environment")?;
        let Some(row) = src.module_of(&plain(f))? else {
            return Ok(&library.no_attrs);
        };
        let read = || {
            let part = (src.olean_part(row)).ok_or_else(|| format!("{f}: no data part"))?;
            let (tt, values) = src.views()?;
            let r = Ref::Value(part.entries);
            let (tt, values) = (&tt, &values);
            Module::attrs_in(&Md::Pack(PackObj { src, tt, values, r }, part))
        };
        let of = (library.core_attrs.get(row as usize)).ok_or("a module's row past the last")?;
        of.get_or_init(read).as_ref().map_err(Clone::clone)
    }

    /// Whether `f` is an `[init]` or a `[builtin_init]` declaration with an initializer.
    pub(super) fn initializes(&self, f: &Name) -> bool {
        let d = plain(f);
        let is = |(of, by): &(Name, Name)| *of == d && !by.is_anonymous();
        let regular = || self.module_of(f).is_some_and(|m| m.inits.iter().any(is));
        regular()
            || self
                .attrs_of(f)
                .is_some_and(|a| a.builtin_inits.iter().any(is))
    }

    /// The place of the library's module `m`.
    pub(crate) fn place(&self, m: &Name) -> Option<usize> {
        self.library.as_ref()?.places.get(m).copied()
    }

    /// Whether the code of module `i` is in a shared library that the run loads.
    pub(crate) fn is_shared(&self, i: usize) -> bool {
        self.library
            .as_ref()
            .and_then(|l| l.shared.get(i))
            .is_some_and(|s| *s)
    }

    /// The C name of module `i`'s initializer for `phase`.
    pub(crate) fn init_symbol(&self, i: usize, phase: crate::name::IrPhases) -> String {
        let m = &self.mods[i];
        crate::name::module_init_fn_name(&m.name, m.package.as_deref(), phase)
    }

    /// Whether module `i` is one of the module system, and its imports, with whether each is `meta`.
    pub(crate) fn header(&self, i: usize) -> (bool, &[(Name, bool)]) {
        (self.mods[i].is_module_ir, &self.mods[i].imports)
    }

    /// Whether module `i` is of Lean's own library, in a library's environment.
    fn is_core(&self, i: usize) -> bool {
        self.library.as_ref().is_some_and(|l| i >= l.own)
    }

    /// The module `m`, the library's or one of Lean's own, which are opened one by one for it, and its
    /// place when it is the library's.
    fn module(&self, m: &Name) -> Result<(Option<usize>, &Module), String> {
        if let Some(i) = self.place(m) {
            return Ok((Some(i), &self.mods[i]));
        }
        let library = self.library.as_ref().ok_or("no library's environment")?;
        let core = library.core.get_or_init(|| {
            let roots: Vec<Name> = (self.mods[..library.own].iter())
                .flat_map(|m| m.imports.iter().map(|(n, _)| n.clone()))
                .filter(|n| !library.places.contains_key(n))
                .collect();
            let env = FileEnv::open_modules(&roots, &library.dirs)?;
            let places = env.mods.iter().enumerate();
            let places = places.map(|(i, m)| (m.name.clone(), i)).collect();
            Ok((env, places))
        });
        let (env, places) = core.as_ref().map_err(Clone::clone)?;
        let i = places
            .get(m)
            .ok_or_else(|| format!("{m}: no module of Lean's"))?;
        Ok((None, &env.mods[*i]))
    }

    /// Whether the library's module `i` imports its module `m`, itself or through others.
    fn reaches(&self, i: usize, m: usize) -> bool {
        let Some(library) = &self.library else {
            return false;
        };
        let imported = library.imported.get_or_init(|| {
            let mut all = vec![vec![0u64; library.own.div_ceil(64)]; library.own];
            // Each after those it imports.
            let mut entered = vec![false; library.own];
            let mut work: Vec<(usize, bool)> = (0..library.own).map(|i| (i, false)).collect();
            while let Some((i, imports_done)) = work.pop() {
                let imports = self.mods[i].imports.iter();
                let imports = imports.filter_map(|(m, _)| library.places.get(m).copied());
                if imports_done {
                    for m in imports {
                        let mut of = std::mem::take(&mut all[i]);
                        of[m / 64] |= 1 << (m % 64);
                        of.iter_mut()
                            .zip(&all[m])
                            .for_each(|(to, more)| *to |= more);
                        all[i] = of;
                    }
                } else if !std::mem::replace(&mut entered[i], true) {
                    work.push((i, true));
                    work.extend(imports.map(|m| (m, false)));
                }
            }
            all
        });
        imported[i][m / 64] >> (m % 64) & 1 == 1
    }

    /// The modules that the environment of module `i` had when it was compiled, in its order.
    fn saw(&self, i: usize) -> Result<Arc<Vec<(Name, Seen)>>, String> {
        let library = self.library.as_ref().ok_or("no library's environment")?;
        if let Some(saw) = library.saw.lock().unwrap().get(&i) {
            return Ok(saw.clone());
        }
        let mut walk = Walk {
            env: self,
            everything: !self.mods[i].is_module_ir,
            seen: FxMap::default(),
            order: Vec::new(),
        };
        let root = Seen {
            data: true,
            all: true,
            ..Seen::default()
        };
        walk.go(&self.mods[i], root)?;
        let how = walk.seen;
        let saw = walk.order.into_iter().map(|m| (m.clone(), how[&m]));
        let saw = Arc::new(saw.collect::<Vec<_>>());
        library.saw.lock().unwrap().insert(i, saw.clone());
        Ok(saw)
    }

    /// The function `f` of Lean's own library, in a library's environment.
    fn find_core(&self, f: &Name) -> Option<(usize, At)> {
        let own = self.library.as_ref()?.own;
        match &self.mods.get(own)?.img {
            Src::Pack(src, WHOLE) => src.ir_row(f).map(|r| (own, At::Row(Ref::Value(r)))),
            _ => self.declared(f).find(|(m, _)| *m >= own),
        }
    }

    /// The library's modules that declare `f`, each once.
    fn declaring(&self, f: &Name) -> Vec<usize> {
        let mut by: Vec<usize> = self.declared(f).map(|(m, _)| m).collect();
        by.retain(|m| !self.is_core(*m));
        by.dedup();
        by
    }

    /// [`FileEnv::find`] in a library's environment: the library's function, else Lean's own. A name
    /// [`FileEnv::linked`] made says whose.
    pub(super) fn find_linked(&self, f: &Name) -> Option<(usize, At)> {
        match linked_to(f) {
            Some((f, Some(i))) => self.declared(&f).find(|(m, _)| *m == i),
            Some((f, None)) => self.find_core(&f),
            None => {
                (self.declared(f).find(|(m, _)| !self.is_core(*m))).or_else(|| self.find_core(f))
            }
        }
    }

    /// The name in a library's environment of the function `f` that module `i` declares.
    pub(crate) fn own_name(&self, i: usize, f: &Name) -> Name {
        match self.declaring(f)[..] {
            [] => f.clone(),
            [m] if m == i && self.find_core(f).is_none() => f.clone(),
            _ => link(f, Some(i)),
        }
    }

    /// The name in a library's environment of the function that the name `f` is in the code of `d`, a
    /// declaration of module `i`: `f`, unless several modules declare it. Nothing reserves the names the
    /// compiler gives the functions it makes (`g._closed_4`, `g._lam_0`): a constant can have one, and
    /// modules that no module imports together can each have one.
    ///
    /// It is that of the module that has the name, of the module itself and those that showed its
    /// environment the name. Of several, no file says which one the code means: the compiler took the
    /// first, but may have made the code of what the definition says, which can be the other. The call
    /// fails then.
    fn linked(&self, i: usize, d: &Name, f: &Name) -> Result<Name, String> {
        let by = self.declaring(f);
        // (another library's, or another module's that this one does not import, is not what it calls)
        let unknown = || {
            let m = &self.mods[i].name;
            format!("unknown declaration '{f}': no module that `{m}` imports has it")
        };
        match by[..] {
            [] => return Ok(f.clone()),
            [m] if self.find_core(f).is_none() => {
                let has = m == i || self.reaches(i, m);
                return has.then(|| f.clone()).ok_or_else(unknown);
            }
            _ => {}
        }
        // (`g._boxed` is `g`'s, and its name is not listed where `g` is a constant)
        let boxed_of = (f.last_str() == Some("_boxed")).then(|| f.prefix());
        let mut has = Vec::new();
        for (m, how) in self.saw(i)?.iter() {
            let (place, module) = self.module(m)?;
            let shows = |f: &Name| module.shows(f, *how);
            if module.declares(f) && (shows(f)? || boxed_of.as_ref().map_or(Ok(false), shows)?) {
                has.push(place);
            }
        }
        has.extend(by.contains(&i).then_some(Some(i)));
        match has[..] {
            [] => Err(unknown()),
            [place] => Ok(link(f, place)),
            _ => Err(format!(
                "cannot tell which `{f}` the function `{}` of the precompiled module `{}` calls: \
                 several of the modules it imports declare one",
                plain(d),
                self.mods[i].name
            )),
        }
    }

    /// The IR declaration `f`, which is at `p` in module `m`, as its file has it.
    pub(super) fn written_at(&self, m: usize, p: At, f: &Name) -> Result<Decl, String> {
        let decode = |o: AnyObj<'_>| Decoder::new().decl(o, Some(f.clone()));
        let d = self.mods[m].img.with(p, decode)?;
        d.map_err(|e| format!("decoding the IR of {f}: {e}"))
    }

    /// The IR declaration `f`, which is at `p` in module `m`; a library's, with the names of the
    /// functions it calls as [`FileEnv::linked`] gives them.
    pub(super) fn decl_at(&self, m: usize, p: At, f: &Name) -> Result<Decl, String> {
        let mut d = self.written_at(m, p, f)?;
        if self.library.is_none() || self.is_core(m) {
            return Ok(d);
        }
        if let Decl::Fdecl { body, .. } = &mut d {
            let mut callees = Vec::new();
            body.callees(&mut callees);
            let mut renamed = FxMap::default();
            for used in callees {
                let to = self.linked(m, f, &used)?;
                if to != used {
                    renamed.insert(used, to);
                }
            }
            if !renamed.is_empty() {
                body.rename_callees(&|f| renamed.get(f).cloned());
            }
        }
        Ok(d)
    }

    /// The function that the declaration `d` of module `m` runs, when it is an `@[extern]` of a C name
    /// that definitions of the libraries have (`@[export]`): its own library's, as the linker binds a
    /// library's own names; else the only one, this process's C functions counted too. (Which of several
    /// native code calls depends on what is loaded, and in what order.)
    fn exported(&self, m: usize, d: &Decl) -> Result<Option<Name>, String> {
        let (Decl::Extern { ext, name, .. }, Some(library)) = (d, &self.library) else {
            return Ok(None);
        };
        let Some(c) = crate::jit::c_symbol(ext).filter(|_| !self.is_shared(m)) else {
            return Ok(None);
        };
        let exports = library.exports.get_or_init(|| {
            let mut all: FxMap<String, Vec<(usize, Name)>> = FxMap::default();
            // (a shared library's are this process's)
            for i in (0..library.own).filter(|i| !library.shared[*i]) {
                let attrs = self.mods[i].attrs();
                for (d, c) in &attrs.unwrap_or_else(|e| crate::interp::throw(e)).exports {
                    let of = (i, self.own_name(i, d));
                    all.entry(c.clone()).or_default().push(of);
                }
            }
            all
        });
        let all = exports.get(c).map_or(&[][..], Vec::as_slice);
        let own = all.iter().filter(|(i, _)| library.of[*i] == library.of[m]);
        let own: Vec<&(usize, Name)> = own.collect();
        let is_own = !own.is_empty();
        let by = if is_own { own } else { all.iter().collect() };
        match by[..] {
            [] => Ok(None),
            [(_, definition)] if is_own || abi::lookup_symbol(c).is_null() => {
                Ok(Some(definition.clone()))
            }
            _ => Err(format!(
                "cannot tell which C function `{c}` the declaration `{}` of the precompiled module `{}` \
                 runs: there are several",
                plain(name),
                self.mods[m].name
            )),
        }
    }

    /// Whether the `@[extern]` declaration `f` of module `i` runs a function of the libraries, and not a C
    /// function that its caller can call ([`FileEnv::exported`]).
    pub(crate) fn runs_lean(&self, i: usize, f: &Name) -> bool {
        let Some((m, p)) = self.find(&self.own_name(i, f)) else {
            return false;
        };
        let d = self.written_at(m, p, f);
        d.is_ok_and(|d| !matches!(self.exported(m, &d), Ok(None)))
    }

    /// The code of `f` ([`Env::code`]) in the environment of the library `number`.
    pub(super) fn linked_code(&self, number: u32, f: FnId) -> Option<Arc<Code>> {
        let name = name_of(f);
        // spec 015 FR74: a name in a body of Lean's own library is the library's.
        let of_core = scoped(f).is_some();
        let (m, p) = match of_core {
            true => self.find_core(&name)?,
            false => self.find(&name)?,
        };
        let scope = match self.is_core(m) {
            true if !of_core => return self.code(intern_in(Scope::Library, &plain(&name))),
            true => Scope::Library,
            false => Scope::Env,
        };
        let d = match self.is_shared(m) {
            // (its shared library's, or nothing)
            true => self.written_at(m, p, &name).map(|d| d.without_body()),
            false => self.decl_at(m, p, &name),
        };
        let runs = |d: Decl| Ok((self.exported(m, &d)?, d));
        let (definition, d) = d.and_then(runs).unwrap_or_else(|e| crate::interp::throw(e));
        if let Some(definition) = definition {
            return self.code(intern(&definition));
        }
        let mut code = compile_in(scope, &d).unwrap_or_else(|e| crate::interp::throw(e));
        code.library = number;
        Some(Arc::new(code))
    }

    /// The declaration `f` as the compiler of a library's code has it: its body, unless the function is
    /// another library's, or calls one that cannot be told; the interpreter says so when it runs.
    pub(super) fn compilers_decl(&self, f: &Name, body: bool) -> Option<Arc<Decl>> {
        let (m, p) = self.find(f)?;
        let d = match body {
            true if self.is_shared(m) => return None,
            true => self.decl_at(m, p, f),
            false => self.written_at(m, p, f),
        };
        let runs_lean = |d: &Decl| !matches!(self.exported(m, d), Ok(None));
        d.ok().map(|d| match runs_lean(&d) {
            true => Arc::new(d.without_code()),
            false => Arc::new(d),
        })
    }

    /// Whether the function `f` is of Lean's own library, in a library's environment.
    pub(super) fn is_cores(&self, f: &Name) -> bool {
        self.library.is_some() && self.find(f).is_some_and(|(m, _)| self.is_core(m))
    }

    /// Whether the function `f` runs as native code there is: Lean's own, or a shared library's.
    pub(super) fn is_native(&self, f: &Name) -> bool {
        self.find(f)
            .is_some_and(|(m, _)| self.is_core(m) || self.is_shared(m))
    }

    /// spec 015 FR77: what the initializers of the library's module `i` do, by its files alone.
    pub(crate) fn listed_steps(&self, i: usize) -> Result<Steps, String> {
        let m = &self.mods[i];
        let decls = sorted_decls(m.decl_names(&mut Decoder::new())?);
        let info = self.module_info(i, &FxMap::default(), &vec![false; self.mods.len()], decls)?;
        crate::library::listed_steps(self, &info).map_err(|e| {
            let file = match &m.olean {
                Olean::Pack(src, _) => src.path.clone(),
                Olean::Path(p) => p.clone(),
                _ => PathBuf::from("its files"),
            };
            format!(
                "cannot load the module `{}` of a precompiled library: {e}. Build it again: remove \
                 {} and run `lake build`",
                m.name,
                file.display()
            )
        })
    }

    /// The name each declaration of the modules has in C.
    pub(crate) fn c_names(&self) -> Result<FxMap<String, Name>, String> {
        let mut dec = Decoder::new();
        let mut names = FxMap::default();
        for m in &self.mods {
            let exports = &m.attrs()?.exports;
            let prefix = package_symbol_prefix(m.package.as_deref());
            for d in m.decl_names(&mut dec)? {
                let exported = exports.get(&d).cloned();
                names.insert(exported.unwrap_or_else(|| d.mangle(&prefix)), d);
            }
        }
        Ok(names)
    }
}

/// The `[builtin_init]` then the `[init]` declarations of a module, each kind in its attribute's order.
pub(super) fn inits(builtin: &[(Name, Name)], regular: &[(Name, Name)]) -> Vec<Init> {
    let of = |builtin| move |(d, i): &(Name, Name)| (d.clone(), i.clone(), builtin);
    let all = builtin.iter().map(of(true));
    all.chain(regular.iter().map(of(false))).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR77: a name that is several modules' says whose it is, and its boxed version is that
    /// one's too.
    #[test]
    fn a_linked_name_says_whose_function_it_is() {
        let f = Name::from_dotted("L.f._closed_0");
        for (of, i) in [(&f, Some(3)), (&f, None), (&f.str("_boxed"), Some(0))] {
            let linked = link(of, i);
            assert_ne!(linked, *of);
            assert_eq!(linked_to(&linked), Some((of.clone(), i)));
            assert_eq!(linked.last_str(), of.last_str().filter(|s| *s == "_boxed"));
            assert_eq!(plain(&linked), *of);
        }
        assert_eq!(linked_to(&f), None);
        assert_eq!(
            link(&f, Some(1)).str("_boxed"),
            link(&f.str("_boxed"), Some(1))
        );
    }
}
