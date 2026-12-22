//! spec 015 FR77: the environment of the precompiled libraries that a run loads in memory
//! ([`crate::library`]): their modules, read from the files Lake names, over Lean's own library.
//!
//! A function of theirs is its module's: its name here says so ([`Name::of`]). A name without an owner is
//! a function of Lean's own library. Each name in the code of a module gets its owner as that code is read
//! ([`Linked::meant`]), so what the importing file, another library or another module declares under it is
//! nothing to it.

use super::*;
use crate::abi;
use crate::code::{Scope, compile_in, intern_in};
use crate::init_order::{self, Init};
use crate::library::{ModuleAt, Steps, Version, closure_object, closure_of};
use crate::name::Owner;
use crate::types::Callable as _;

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
    /// This environment, once shared, for compiling code just in time.
    me: OnceLock<std::sync::Weak<Linked>>,
}

/// A module of the libraries.
struct Own {
    owner: Owner,
    /// The library it is in.
    library: usize,
    /// Which build it is.
    version: Version,
    /// Its attributes, those of what it hides from its importers too, as they are first asked for.
    attrs: OnceLock<Result<Attrs, String>>,
    /// [`Linked::seen_by`], once asked for.
    sees: OnceLock<Result<FxSet<Name>, String>>,
}

/// The row that stands for all the modules of a pack ([`Linked::add_core`]).
const WHOLE: u32 = u32::MAX;

impl Linked {
    /// The environment of the libraries `number`: the modules `modules`, each of the library `of` says, read
    /// from the files they name, and Lean's own library, found under `dirs` (the modules alone without any).
    pub fn open(
        number: u32,
        modules: &[ModuleAt],
        of: Vec<usize>,
        dirs: &[PathBuf],
    ) -> Result<Linked, String> {
        let mut linked = Linked {
            number,
            files: FileEnv::empty(),
            own: Vec::new(),
            places: FxMap::default(),
            owners: FxMap::default(),
            core_attrs: Vec::new(),
            no_attrs: Attrs::default(),
            core_modules: Default::default(),
            unclear: Default::default(),
            closures: Default::default(),
            codes: Default::default(),
            decoded: Default::default(),
            me: OnceLock::new(),
        };
        let mut dec = Decoder::new();
        for (m, library) in modules.iter().zip(of) {
            let files = &mut linked.files;
            let e = |e: String| format!("{}: {e}", m.name);
            let (img, olean) = if let Some(pack) = m.pack() {
                let src = match files.packs.get(pack) {
                    Some(src) => src.clone(),
                    None => {
                        let src = PackSrc::open(pack).map_err(e)?;
                        files.packs.insert(pack.clone(), src.clone());
                        src
                    }
                };
                let row = (src.module_row(&m.name))
                    .ok_or_else(|| e(format!("not in {}", pack.display())))?;
                (Src::Pack(src.clone(), row), Olean::Pack(src, row))
            } else {
                let olean = m.files.first().ok_or_else(|| e("it has no file".into()))?;
                let ir = match &m.ir[..] {
                    [] => std::slice::from_ref(olean),
                    parts => parts,
                };
                let open = || Image::open_chain(ir).map_err(err(&ir[0]));
                let img = shared_image(ir, open);
                (Src::Image(img.map_err(e)?), Olean::Parts(m.files.clone()))
            };
            files.add_module(m.name.clone(), None, img, olean, &mut dec)?;
            let owner = Owner::of(&m.name, m.version);
            linked.places.insert(m.name.clone(), linked.own.len());
            linked.owners.insert(owner, linked.own.len());
            linked.own.push(Own {
                owner,
                library,
                version: m.version,
                attrs: OnceLock::new(),
                sees: OnceLock::new(),
            });
        }
        if !dirs.is_empty() {
            linked.add_core(dirs, &mut dec)?;
        }
        linked.files.by_hash.sort_unstable();
        Ok(linked)
    }

    /// Lean's own library, for the code of a library: the pack of a toolchain that holds it whole, as
    /// one module, whose declarations are found by their names (nothing read of the others); else the
    /// modules the library's import. Every import is one of them, or in the library.
    fn add_core(&mut self, dirs: &[PathBuf], dec: &mut Decoder) -> Result<(), String> {
        let prelude = Name::from_dotted("Init.Prelude");
        let held = held_by_pack(dirs, &prelude, &mut |p| PackSrc::open(p).ok());
        let whole = held.filter(|(src, ..)| src.module_count() > 1);
        let mut seen: FxSet<Name> = self.places.keys().cloned().collect();
        for i in 0..self.own.len() {
            for (import, _) in self.files.mods[i].imports.clone() {
                match &whole {
                    None => self.files.load_module(&import, dirs, &mut seen, dec)?,
                    Some((src, ..)) => {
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
        if let Some((src, ..)) = whole {
            let rows = 0..src.module_count();
            self.core_attrs = rows.map(|_| OnceLock::new()).collect();
            self.files.mods.push(Module {
                name: Name::from_dotted("Init"),
                library: true,
                img: Src::Pack(src.clone(), WHOLE),
                olean: Olean::Pack(src, WHOLE),
                package: None,
                is_module_ir: true,
                imports: Vec::new(),
                inits: Vec::new(),
                decls: Vec::new(),
                attrs: OnceLock::new(),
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
        let read = || {
            let part = (src.olean_part(row)).ok_or_else(|| format!("{f}: no data part"))?;
            let (tt, values) = src.views()?;
            let r = Ref::Value(part.entries);
            let (tt, values) = (&tt, &values);
            Module::attrs_in(&Md::Pack(PackObj { src, tt, values, r }, part))
        };
        let of = self.core_attrs.get(row as usize);
        let of = of.ok_or("a module's row past the last")?;
        of.get_or_init(read).as_ref().map_err(Clone::clone)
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
                            .with_md(|md| md.entries("Lean.IR.declMapExt"))?;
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

    /// The modules that have a function `f`, by their places, each as often as it declares one: Lean's own
    /// library as the one after the libraries'.
    fn having(&self, f: &Name) -> Vec<usize> {
        let lean = self.own.len();
        let of = self.files.declared(f).map(|(m, _)| m);
        let mut by: Vec<usize> = of.filter(|m| *m < lean).collect();
        by.extend(self.find_core(f).map(|_| lean));
        by
    }

    /// Whether module `i` declares two functions `f` whose code is not the same. (`Lean.compileDecl` of a
    /// function that has code already gives it the same again.)
    fn has_two(&self, i: usize, f: &Name) -> Result<bool, String> {
        let its = self.files.declared(f).filter(|(m, _)| *m == i);
        let its = its.map(|(m, p)| self.written_at(m, p, f));
        let its = its.collect::<Result<Vec<Decl>, String>>()?;
        Ok(its.windows(2).any(|two| two[0] != two[1]))
    }

    /// The function that module `i` calls by the name `f`, or partially applies (`closed_over`): that of the
    /// one module that has it, of those that module `i` sees.
    ///
    /// An error where it sees several, or one that has two. Lean's compiler makes names that a program may
    /// declare too (`g._redArg` of a function `g`), and takes the function that Lean finds first under a name,
    /// whichever is meant: no type and no term tells. A closure over a function `g` runs its boxed version where
    /// it has one, by the `g` that Lean finds first: its name `g._boxed` is as unclear as `g` is.
    pub fn meant(&self, i: usize, f: &Name, closed_over: bool) -> Result<Name, String> {
        let lean = self.own.len();
        let mut names = vec![f.clone()];
        names.extend((closed_over && f.last_str() == Some("_boxed")).then(|| f.prefix()));
        let mut by: Vec<(usize, &Name)> = Vec::new();
        for f in &names {
            by.extend(self.having(f).into_iter().map(|m| (m, f)));
        }
        let unclear = |which: String| {
            Err(format!(
                "cannot tell which function the precompiled module `{}` uses as `{f}`: {which}. Lean's compiler \
                 makes such names too: rename the function that has one",
                self.files.mods[i].name
            ))
        };
        let of = |m: usize| {
            for f in names.iter().filter(|_| m < lean) {
                let is_there_twice = by.iter().filter(|by| **by == (m, f)).count() > 1;
                if is_there_twice && self.has_two(m, f)? {
                    return unclear(format!(
                        "`{}` has two functions `{f}`",
                        self.files.mods[m].name
                    ));
                }
            }
            Ok(match m == lean {
                true => f.clone(),
                false => self.owned(m, f),
            })
        };
        match by[..] {
            [] => return Err(format!("(interpreter) unknown declaration '{f}'")),
            [(first, _), ref rest @ ..] if rest.iter().all(|(m, _)| *m == first) => {
                return of(first);
            }
            _ => {}
        }
        let sees = self.seen_by(i)?;
        let mut seen: Vec<(usize, Name, &Name)> = Vec::new();
        for &(m, f) in &by {
            let name = match m == lean {
                true => self.core_module(f)?,
                false => Some(self.files.mods[m].name.clone()),
            };
            // (one that is not found is taken for one that it sees)
            if m == i || name.as_ref().is_none_or(|name| sees.contains(name)) {
                seen.push((m, name.unwrap_or_else(|| Name::from_dotted("Lean")), f));
            }
        }
        seen.dedup();
        match seen[..] {
            [(first, ..), ref rest @ ..] if rest.iter().all(|(m, ..)| *m == first) => of(first),
            // (none that it sees: its code was made with other imports than it has now)
            [] => unclear("several modules that it does not import have one".into()),
            _ => {
                let which = seen.iter().map(|(_, m, f)| format!("`{f}` of `{m}`"));
                unclear(which.collect::<Vec<_>>().join(" or "))
            }
        }
    }

    /// The IR declaration `f`, which is at `p` in module `m`, as its file has it.
    fn written_at(&self, m: usize, p: At, f: &Name) -> Result<Decl, String> {
        let decode = |o: AnyObj<'_>| Decoder::new().decl(o, Some(f.clone()));
        let d = self.files.mods[m].img.with(p, decode)?;
        d.map_err(|e| format!("decoding the IR of {f}: {e}"))
    }

    /// The IR declaration `f`; with `body`, the names in its body are the functions they mean
    /// ([`Linked::meant`]). One that nothing can be found for has a name that says why when it is called.
    fn decl(&self, f: &Name, body: bool) -> Option<Decl> {
        let (m, p) = self.find(f)?;
        let d = self.written_at(m, p, f);
        let mut d = d.unwrap_or_else(|e| crate::interp::throw(e));
        if let Decl::Fdecl { body: b, .. } = &mut d
            && body
            && f.owner().is_some()
        {
            b.map_callees(&mut |g, closed_over| {
                self.meant(m, g, closed_over)
                    .unwrap_or_else(|why| self.no_function(g, why))
            });
        }
        Some(d)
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
        let d = self.decl(&name, true)?;
        let code = compile_in(Scope::Library, &d);
        let mut code = code.unwrap_or_else(|e| crate::interp::throw(e));
        if name.owner().is_some() {
            code.library = self.number;
        }
        Some(Arc::new(code))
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
            let body = |d: &Name| crate::jit::JitEnv::body(self, d);
            let is_constant = |d: &&Name| {
                !crate::jit::aot::is_closed_term(d)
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

    /// The declarations of the libraries' module `i` that are functions of a name of its own in C: its
    /// externs, and the definitions it exports, each with that name.
    pub fn in_c(&self, i: usize) -> Result<Vec<(String, Decl)>, String> {
        let m = &self.files.mods[i];
        let mut dec = Decoder::new();
        let mut in_c = Vec::new();
        for &p in &m.decls {
            // `Decl.extern`
            let d = m.img.with(p, |o| match o.tag() {
                Ok(1) => dec.decl(o, None).map(Some),
                Ok(_) => Ok(None),
                Err(e) => Err(e),
            })?;
            let d = d.map_err(|e| format!("{}: {e}", m.name))?;
            in_c.extend(d.and_then(|d| Some((d.c_symbol()?.to_string(), d))));
        }
        for (d, symbol) in &self.own_attrs(i)?.exports {
            let d = self.decl(&self.owned(i, d), false);
            in_c.extend(d.map(|d| (symbol.clone(), d)));
        }
        Ok(in_c)
    }

    /// What the attributes of module `i` say initializes its declarations.
    pub fn initializers(&self, i: usize) -> Result<FxMap<Name, Name>, String> {
        let builtin = self.own_attrs(i)?.builtin_inits.iter();
        let all = self.files.mods[i].inits.iter().chain(builtin);
        let named = all.filter(|(_, by)| !by.is_anonymous());
        Ok(named.cloned().collect())
    }

    /// The name each declaration of the modules has in C.
    pub fn c_names(&self) -> Result<FxMap<String, Name>, String> {
        let mut dec = Decoder::new();
        let mut names = FxMap::default();
        for (i, m) in self.files.mods.iter().enumerate().take(self.own.len()) {
            let exports = &self.own_attrs(i)?.exports;
            let prefix = package_symbol_prefix(m.package.as_deref());
            for d in m.decl_names(&mut dec)? {
                let exported = exports.get(&d).cloned();
                names.insert(exported.unwrap_or_else(|| d.mangle(&prefix)), d);
            }
        }
        Ok(names)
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

    /// Nothing of this process is a function of the libraries, whatever symbols it has.
    fn own_object(
        &self,
        f: &Name,
        _: Option<crate::code::World>,
        _: crate::interp::Kind,
    ) -> Option<Option<abi::Object>> {
        f.owner().map(|_| None)
    }

    /// One symbol for each function: the libraries' have the id of the pair of the module and the name in
    /// theirs, whatever else has that name.
    fn symbol_stem(&self, f: &Name) -> String {
        match f.owner() {
            None => f.mangle("l_"),
            Some(_) => format!("{}.{}", f.mangle("lp_"), intern(f)),
        }
    }

    /// `@[export]` gives a function of the libraries nothing: only C could call it by that name.
    fn export_name(&self, f: &Name) -> Option<String> {
        if f.owner().is_some() {
            return None;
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
            Some(_) => (self.decl(f, false)).is_some_and(|d| crate::c_types::links(&d)),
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

impl crate::jit::JitEnv for Linked {
    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        if let Some(d) = self.decoded.read().unwrap().get(f) {
            return d.clone();
        }
        let d = self.decl(f, true).map(Arc::new);
        self.decoded.write().unwrap().insert(f.clone(), d.clone());
        d
    }

    fn signature(&self, f: &Name) -> Option<crate::types::Signature> {
        let d = self.decl(f, false).map(Arc::new);
        d.map(crate::types::Signature::new)
    }

    fn id(&self, f: &Name) -> FnId {
        intern_in(Scope::Library, f)
    }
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
}
