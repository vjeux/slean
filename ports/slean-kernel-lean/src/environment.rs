//! The kernel environment over `Lean.Kernel.Environment` objects (`kernel/environment.cpp`
//! and `kernel/quot.cpp`'s `add_quot` of Lean v4.37.0).

use crate::ahead::Asked;
use crate::exception::{R, exception, other};
use crate::headers::ImportRead;
use crate::open::{self, Open};
use crate::records::{self, Read, Record, Records};
use lean_obj::{Obj, Shared, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoApi, Declaration, DeclarationView, DefinitionSafety,
};
use lean_types::lean::environment::{EnvironmentHeader, Exception, KernelEnvironment};
use lean_types::prelude::*;
use slean_base::hash::Digest;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_olean::agree::Look;
use slean_rt::containers::const_map::ConstMapExt as _;
use std::convert::Infallible;
use std::sync::Arc;

lean_obj::import! {
    fn lean_environment_mark_quot_init(env: Obj) -> Obj = "lean_environment_mark_quot_init";
    fn lean_kernel_record_unfold(d: Obj, n: Obj) -> Obj = "lean_kernel_record_unfold";
    fn lean_kernel_get_diag(env: Obj) -> Obj = "lean_kernel_get_diag";
    fn lean_kernel_set_diag(env: Obj, d: Obj) -> Obj = "lean_kernel_set_diag";
    fn lean_kernel_diag_is_enabled(d: Obj) -> u8 = "lean_kernel_diag_is_enabled";
}

/// `diagnostics` (a `Kernel.Diagnostics` object).
pub(crate) struct Diagnostics(Obj);

impl Diagnostics {
    /// `record_unfold`.
    pub(crate) fn record_unfold(&mut self, decl_name: &Name) {
        let old = std::mem::replace(&mut self.0, Obj::boxed(0));
        self.0 = lean_kernel_record_unfold(old, decl_name.obj().clone());
    }
    /// `Kernel.Diagnostics.isEnabled`.
    pub(crate) fn is_enabled(&self) -> bool {
        lean_kernel_diag_is_enabled(self.0.clone()) != 0
    }
}

/// A `Kernel.Environment` object, for its imported constants and whatever else it has beside constants: what the
/// constants of its own file are, [`Environment`] says.
#[derive(Clone)]
pub struct Imports(Obj);

impl Imports {
    /// Wraps a `Kernel.Environment` object (owned).
    pub fn from_obj(o: Obj) -> Imports {
        Imports(o)
    }
    pub(crate) fn obj(&self) -> &Obj {
        &self.0
    }
    pub(crate) fn object(&self) -> &KernelEnvironment {
        KernelEnvironment::cast_ref(&self.0)
    }

    /// `get_diag`.
    pub(crate) fn get_diag(&self) -> Diagnostics {
        Diagnostics(lean_kernel_get_diag(self.0.clone()))
    }

    /// The environment's immutable imported-constants map (`constants.map₁`), made once by the
    /// `importModules` (or `mkEmptyEnvironment`) the environment comes from and shared by every
    /// environment made from it by adding declarations: an identity of its imported constants
    /// (spec 014 FR15).
    pub(crate) fn imports_identity(&self) -> Obj {
        let constants = self.object().constants_unrecorded();
        constants.imported_obj().clone()
    }

    /// Where [`Imports::imports_identity`] lies: no other imports' lies there while an environment of these is alive.
    pub fn imports_at(&self) -> usize {
        self.object().constants_unrecorded().imported_obj().addr()
    }

    /// This environment with `constants` (another one's [`Environment::constants`]) instead of its own.
    pub(crate) fn with_constants(&self, constants: Obj) -> Imports {
        let env = KernelEnvironment::from_obj(self.0.clone());
        let env = env.update_constants_unrecorded(|_| lean_obj::Value::from_obj(constants));
        Imports(env.into_obj())
    }

    /// The imported constant `n`, from `constants.map₁`.
    pub(crate) fn imported(&self, n: &Name) -> Option<&ConstantInfo> {
        self.object().constants_unrecorded().imported_get(n)
    }

    /// `is_quot_initialized`: the environment's `quotInit` field, read in place. Through
    /// `lean_environment_quot_init` (owned) it took and dropped a reference to the multi-threaded
    /// environment, two atomic updates, at every recursor reduction (`reduce_recursor` asks it
    /// first): 0.6% of lean-bench core/grind's instructions.
    pub(crate) fn is_quot_initialized(&self) -> bool {
        self.object().quot_init()
    }
}

/// `environment`: its imported constants as Lean's object has them, and the constants of its own as they got in (spec
/// 014 FR98), whatever Lean's object says of those by now.
#[derive(Clone)]
pub struct Environment {
    imports: Imports,
    own: Records,
    /// Where it's noted which constants of its own it's asked for, and what they were: for a check that's made ahead of its turn.
    asked: Option<Arc<Asked>>,
}

impl std::ops::Deref for Environment {
    type Target = Imports;
    fn deref(&self) -> &Imports {
        &self.imports
    }
}

/// A constant of an environment.
pub(crate) enum Found<'a> {
    Imported(&'a ConstantInfo),
    Own(&'a Arc<Record>),
}

impl<'a> Found<'a> {
    pub(crate) fn info(&self) -> &'a ConstantInfo {
        match self {
            Found::Imported(c) => c,
            Found::Own(r) => r.info(),
        }
    }
}

impl Environment {
    /// What the kernel knows as the `Kernel.Environment` object `o` (owned): an error where that has a constant which
    /// never got in through [`Environment::with`], a pointer that something else wrote into Lean's map, say.
    pub(crate) fn of(o: Obj) -> R<Environment> {
        let imports = Imports(o);
        let own = records::of(&imports).map_err(|n| exception(&records::never_got_in(&n)))?;
        Ok(Environment::of_records(imports, own))
    }
    /// The one with the constants `own`, as it was once.
    pub(crate) fn of_records(imports: Imports, own: Records) -> Environment {
        let asked = None;
        Environment {
            imports,
            own,
            asked,
        }
    }
    /// This one, which notes in `asked` what it's asked for.
    pub(crate) fn asking(&self, asked: Arc<Asked>) -> Environment {
        Environment {
            asked: Some(asked),
            ..self.clone()
        }
    }
    /// Where that's noted.
    pub(crate) fn asked(&self) -> Option<&Asked> {
        self.asked.as_deref()
    }
    pub(crate) fn into_obj(self) -> Obj {
        self.imports.0
    }
    /// Lean's object of it. Where it's noted what it's asked for, that's all of it then: whoever has the object can go by anything in it.
    pub(crate) fn obj(&self) -> &Obj {
        if let Some(asked) = &self.asked {
            asked.all();
        }
        self.imports.obj()
    }

    /// All its constants, as Lean has them.
    pub(crate) fn constants(&self) -> Obj {
        let env = KernelEnvironment::cast_ref(self.obj());
        env.constants_unrecorded().clone().into_obj()
    }

    /// All constants of its own. Where it's noted what it's asked for, that's all of them then.
    pub(crate) fn own(&self) -> &Records {
        if let Some(asked) = &self.asked {
            asked.all();
        }
        &self.own
    }

    /// `set_diag`.
    pub(crate) fn set_diag(&self, d: &Diagnostics) -> Environment {
        self.but(lean_kernel_set_diag(self.obj().clone(), d.0.clone()))
    }

    /// This environment as the object `o`, whose constants are the same.
    fn but(&self, o: Obj) -> Environment {
        Environment::of_records(Imports(o), self.own.clone())
    }

    pub(crate) fn mark_quot_initialized(&self) -> Environment {
        self.but(lean_environment_mark_quot_init(self.obj().clone()))
    }

    /// `find`: `Kernel.Environment.find?` (`lean_environment_find`), which records nothing here:
    /// what of the constant a check reads, its statement or its value, is the check's to record
    /// ([`crate::nbe_bridge`]'s loader). `name` is the fingerprint of the name `n`, taken of the kernel's own terms:
    /// Lean's object `n` finds imported constants alone.
    pub(crate) fn find(&self, n: &Name, name: impl FnOnce() -> Digest) -> Option<Found<'_>> {
        let imported = self.imported(n).map(Found::Imported);
        imported.or_else(|| self.own_of(&name()).map(Found::Own))
    }

    /// The constant of its own whose name has this fingerprint. A check comes by them here, by [`Environment::own`] and by [`Environment::obj`]
    /// alone, and each notes it: that's what makes an answer hold in another environment (`proofs/kernel-beside`). ([`Imports::object`] has
    /// them, too: whoever asks that one asks of the imports.)
    pub(crate) fn own_of(&self, name: &Digest) -> Option<&Arc<Record>> {
        let found = self.own.get(name);
        if let Some(asked) = &self.asked {
            asked.note(*name, found);
        }
        found
    }

    /// `add(constant_info)` for each of `constants`, with what was read of it, and what is to be asked of them yet (`open`). The
    /// one way for a constant into an environment.
    pub(crate) fn with(
        &self,
        constants: Vec<(ConstantInfo, Read)>,
        open: Option<Arc<Open>>,
    ) -> Environment {
        let mut own = self.own.clone();
        let mut o = KernelEnvironment::from_obj(self.obj().clone());
        for (info, read) in constants {
            o = insert(o, info.clone());
            own = own.with(Record::new(info, read, open.clone()));
        }
        records::note(&o, own.clone());
        Environment::of_records(Imports(o.into_obj()), own)
    }

    /// This environment and `constants`, for an exception to show: the kernel takes in none of them.
    pub(crate) fn shown_with(&self, constants: Vec<ConstantInfo>) -> Imports {
        let o = KernelEnvironment::from_obj(self.obj().clone());
        Imports(constants.into_iter().fold(o, insert).into_obj())
    }
}

/// `env` with the constant `info` in Lean's map.
fn insert(env: KernelEnvironment, info: ConstantInfo) -> KernelEnvironment {
    let n = records::name_of(&info).clone();
    env.update_constants_unrecorded(|cs| cs.insert(n, info))
}

/// The constants that the declaration `d` declares, as `add(d, false)` adds them: as Lean's kernel's `add_axiom` ...
/// `add_mutual` do with `check` false (a mutual block's own shape is checked all the same). What an inductive block
/// and the quotient package declare is slean-kernel's to say ([`crate::nbe_bridge::add_unchecked`]).
pub(crate) fn constants_of(env: &Environment, d: &Declaration) -> R<Vec<ConstantInfo>> {
    match d.view() {
        DeclarationView::MutualDefnDecl { defns } => {
            let shape = |m| Err(other(env, m));
            match defns.iter().next() {
                None => return shape("invalid empty mutual definition"),
                Some(v) if v.safety() == DefinitionSafety::Safe => {
                    return shape(
                        "invalid mutual definition, declaration is not tagged as unsafe/partial",
                    );
                }
                Some(_) => {}
            }
            Ok(defns
                .iter()
                .map(|v| ConstantInfo::defn_info(v.clone()))
                .collect())
        }
        DeclarationView::QuotDecl | DeclarationView::InductDecl { .. } => Err(exception(
            "an inductive block or the quotient package is added by slean-kernel",
        )),
        // `constant_info(declaration)`: an axiom's, definition's, theorem's or opaque
        // constant's declaration is its constant info (the constructor tags agree).
        _ => Ok(vec![lean_obj::retype_ref::<_, ConstantInfo>(d).clone()]),
    }
}

/// What the kernel took into an environment, for whoever writes or answers from Lean's objects (spec 014 FR99).
pub struct TakenIn(Result<Taken, String>);

struct Taken {
    /// The import that gave the environment's imported constants, asked for once (spec 014 FR108). It's never kept without the environment
    /// ([`records::import`]).
    import: Option<Arc<records::Import>>,
    env: Environment,
}

impl TakenIn {
    /// Over the constants that an import gave, whichever that was (spec 014 FR105).
    pub fn of(env: &KernelEnvironment) -> TakenIn {
        TakenIn::if_so(env, records::is_an_import_s)
    }

    /// The same for who goes by what the import `read` ([`import_of`]): it has to be the one that gave these constants.
    pub fn of_import(env: &KernelEnvironment, read: &Arc<ImportRead>) -> TakenIn {
        TakenIn::if_so(env, |import, env| records::is_given_by(import, env, read))
    }

    /// The same where that is so of the import that gave these constants, if one did.
    fn if_so(
        env: &KernelEnvironment,
        is_so: impl FnOnce(Option<&records::Import>, &Imports) -> bool,
    ) -> TakenIn {
        let imports = Imports(env.obj().clone());
        let import = records::import(&imports);
        let is_so = is_of_imports(is_so(import.as_deref(), &imports));
        let env = is_so.and_then(|()| taken_into(env));
        TakenIn(env.map(|env| Taken { import, env }))
    }

    /// The same of an environment that a file or a command makes of `from`, which it was given: it has to have that one's imported
    /// constants.
    pub fn over(env: &KernelEnvironment, from: &KernelEnvironment) -> TakenIn {
        TakenIn(has_the_imports_of(env, from).and_then(|()| TakenIn::of(env).0))
    }

    /// Whether the environment is one that the kernel made, over the constants that its imports have. In any other nothing is known of a
    /// constant.
    pub fn is_known(&self) -> bool {
        self.0.is_ok()
    }

    /// Where the constant `n` is an import's: which of the import's modules it's of, and where the data of that one lies.
    pub fn module_of(&self, n: &Name) -> Option<(usize, usize)> {
        let Taken { import, env } = self.0.as_ref().ok()?;
        let is_there = env.imported(n).is_some_and(|c| records::name_of(c) == n);
        import.as_ref().filter(|_| is_there)?.module_of(env, n)
    }

    /// The constants of the environment's own that are axioms of their own for having got in without a check (spec 014 FR103).
    pub fn unchecked(&self) -> Vec<Name> {
        let mut all = Vec::new();
        if let Ok(env) = self.env()
            && env.own().any_open()
        {
            env.own().each(&mut |r| {
                if open::is_an_axiom(r, env) {
                    all.push(records::name_of(r.info()).clone());
                }
            });
        }
        all
    }

    /// Whether `info`, what Lean's map has for `n`, is the import's constant of that name or says now what got in under it, and
    /// isn't an axiom of its own for having got in without a check (spec 014 FR103); where it has none, whether none got in.
    pub fn has(&self, n: &Name, info: Option<&ConstantInfo>) -> bool {
        let Ok(env) = self.env() else { return false };
        match (env.imported(n), info) {
            (Some(c), Some(info)) => c.obj().ptr_eq(info.obj()) && records::name_of(c) == n,
            (Some(_), None) => false,
            (None, info) => {
                let got_in = crate::nbe_bridge::got_in(env, n);
                let is_an_axiom = |r: &Arc<Record>| open::is_an_axiom(r, env);
                crate::nbe_bridge::says_what_got_in(env, got_in.as_deref(), info)
                    && !got_in.as_ref().is_some_and(is_an_axiom)
            }
        }
    }

    /// Where a report on axioms goes from the environment's own constant `n`, by what the kernel took in ([`slean_kernel::said::Said::leads_to`]), and whether it's
    /// an axiom of its own. `None` where that can't be told: then Lean's objects say it. (Whether those say what the kernel took in isn't asked here: [`Self::has`].)
    pub fn leads_to(
        &self,
        n: &Name,
        names: &mut crate::names::NamesOnce,
    ) -> Option<(bool, Vec<u32>)> {
        let env = self.env().ok()?;
        if env.imported(n).is_some() {
            return None;
        }
        let got_in = crate::nbe_bridge::got_in(env, n)?;
        let said = got_in.said()?;
        let is_an_axiom = said.is_axiom() || open::is_an_axiom(&got_in, env);
        Some((is_an_axiom, said.leads_to(names)?))
    }

    fn env(&self) -> Result<&Environment, Vec<String>> {
        let taken = self.0.as_ref().map_err(|why| vec![why.clone()])?;
        Ok(&taken.env)
    }

    /// Unless `own`, what Lean's map has now, are the environment's own constants, all of them as they got in: what the kernel has to
    /// say of each that isn't.
    pub fn check_declared(&self, own: &[ConstantInfo]) -> Result<(), Vec<String>> {
        let all: Vec<_> = own.iter().map(|c| Shared::new(c.clone())).collect();
        let each: Vec<usize> = (0..all.len()).collect();
        let object = |c: usize| Ok::<_, Infallible>(all[c].get().clone());
        let held = crate::nbe_bridge::written_otherwise(self.env()?, &all[..], &each, &[], object);
        none_said(held.unwrap_or_else(|e| match e {}).otherwise)
    }

    /// Unless the constants of the environment's own that got in without a check are right, and what was built on such ones (spec
    /// 014 FR103): what the kernel has to say of each that isn't, with `words` for an exception. For who `asks` for constants
    /// without a check, nobody checks them.
    pub fn check_open(
        &self,
        asks: bool,
        words: &dyn Fn(&Exception) -> String,
    ) -> Result<(), Vec<String>> {
        if asks {
            return Ok(());
        }
        let env = self.env()?;
        let mut said = open::said(env, words);
        said.sort();
        match said.is_empty() {
            true => Ok(()),
            false => Err(said),
        }
    }

    /// Unless the constant `n` of the environment's own is right, where it got in without a check or rests on one that did: what the
    /// kernel has to say of that.
    pub fn check_one(&self, n: &Name, words: &dyn Fn(&Exception) -> String) -> Result<(), String> {
        let env = self.env().map_err(|why| why.join("\n"))?;
        match crate::nbe_bridge::got_in(env, n) {
            Some(r) => open::said_of(&r, env, words),
            None => Err(records::never_got_in(n)),
        }
    }

    /// [`TakenIn::check_saved`] of the module's own file `pack`, which is about to be written (spec 017 DEC-15): read as an importer reads it. A yes is right. Where
    /// it isn't one, the module's official files are made of this file, and what's asked of these says what's wrong with it, if anything is.
    pub fn check_file(
        &self,
        pack: &slean_pack::raw::Pack,
        header: &slean_olean::agree::Header,
        axioms: &AxiomsSaid,
    ) -> Result<(), Vec<String>> {
        let isnt =
            |why: &dyn std::fmt::Display| vec![format!("the module isn't what was checked: {why}")];
        let file = crate::in_file::InFile::of(pack).map_err(|e| isnt(&e))?;
        let (whole, shown) = file.constants().map_err(|e| isnt(&e))?;
        let says_header = |p: &slean_pack::adapter::PartInfo| {
            let imports = slean_pack::adapter::imports_in(pack, p.imports);
            p.is_module == header.is_module && imports.is_ok_and(|its| its == header.imports)
        };
        let data = file
            .parts
            .iter()
            .filter(|p| p.level < slean_pack::format::Level::Ir as u8);
        if crate::nbe_bridge::are_as_read(self.env()?, &file, &whole, &shown)
            && file.has_each_once()
            && data.clone().all(says_header)
            && file.says_axioms(axioms)
            && file.says_kinds(&whole)
        {
            return Ok(());
        }
        let files = slean_pack::adapter::module_files_of(pack, 0).map_err(|e| isnt(&e))?;
        let data = files
            .into_iter()
            .filter(|(p, _)| p.level < slean_pack::format::Level::Ir as u8);
        let data = data.map(|(p, bytes)| (format!("part {}", p.level), bytes));
        let img = slean_olean::image::Image::of_saved(data).map_err(|e| isnt(&e))?;
        self.check_saved(&img, header, axioms)
    }

    /// The same of the module in `img`, whose files are about to be written: unless they hold the environment's own constants, all of
    /// them as they got in, each as it is or as a module shows it to its importers, and say of themselves what they are, in the numbers
    /// that Lean keeps beside its names, levels and terms and believes; and unless each says what `header` and `axioms` do, and of no constant that it was declared as another
    /// kind than it is.
    pub fn check_saved(
        &self,
        img: &slean_olean::image::Image,
        header: &slean_olean::agree::Header,
        axioms: &AxiomsSaid,
    ) -> Result<(), Vec<String>> {
        let isnt =
            |why: &dyn std::fmt::Display| vec![format!("the module isn't what was checked: {why}")];
        let wrong = |e| isnt(&e);
        let env = self.env()?;
        let (whole, shown) = crate::saved::constants(img).map_err(wrong)?;
        let (all, mut objects) = (crate::saved::InFiles(img), crate::saved::Objects::new(img));
        let object = |c| objects.constant(c);
        let held = crate::nbe_bridge::written_otherwise(env, &all, &whole, &shown, object);
        let held = held.map_err(wrong)?;
        none_said(held.otherwise)?;
        // (What the kernel's own terms can't hold was compared with all that its objects are made of, these numbers too; and for each that
        // is what the kernel read, they were asked with the rest.)
        let look = |c| match held.as_read.contains(&c) {
            true => Look::AtItsName,
            false if held.unfit.contains(&c) => Look::Away,
            false => Look::AtAll,
        };
        let parts = slean_olean::agree::each_part(img, look).map_err(wrong)?;
        for part in &parts {
            if slean_olean::agree::Header::of(img, part).map_err(wrong)? != *header {
                return Err(isnt(&"its header, `module` and the imports, was changed"));
            }
        }
        if !crate::saved::says_axioms(img, &parts, axioms).map_err(wrong)? {
            return Err(isnt(&"its list of what its constants rest on was changed"));
        }
        match crate::saved::says_kinds(img, &parts, &whole).map_err(wrong)? {
            true => Ok(()),
            false => Err(isnt(
                &"its list of what its constants were declared as was changed",
            )),
        }
    }
}

/// What the list of axioms of a module has to say, which its importers believe (spec 014 FR99): what stands for all that its entries are
/// made of (`exportedAxiomsExt`'s), if it has any.
pub struct AxiomsSaid(pub(crate) Option<Digest>);

impl AxiomsSaid {
    /// Those of `entries`, as they are now.
    pub fn of(entries: &lean_obj::LArray<Obj>) -> AxiomsSaid {
        let any = !entries.is_empty();
        AxiomsSaid(any.then(|| crate::unfit::made_of(entries.as_obj())))
    }
}

/// `env` with its own constants, or that one of these never got in.
fn taken_into(env: &KernelEnvironment) -> Result<Environment, String> {
    crate::initialize();
    let imports = Imports(env.obj().clone());
    let own = records::of(&imports).map_err(|n| records::never_got_in(&n))?;
    Ok(Environment::of_records(imports, own))
}

/// An error for each of the constants `otherwise`, if there are any.
fn none_said(otherwise: Vec<Name>) -> Result<(), Vec<String>> {
    let mut said: Vec<String> = otherwise.iter().map(records::changed).collect();
    said.sort();
    said.dedup();
    match said.is_empty() {
        true => Ok(()),
        false => Err(said),
    }
}

/// The imported constants that `env` has are what the import gave that `read` this (spec 014 FR105): said by who made that import.
pub fn note_import(env: &KernelEnvironment, read: Arc<ImportRead>) {
    records::note_import(env, read, Arc::default());
}

/// What a snapshot has to say of the environments that lie in it (spec 014 FR98), whose header's are `headers`, one for each scope: of each
/// one that the kernel took constants into, over the imported ones that a header's has, and that somebody has still, the digest of its
/// constants; and what the snapshot said that the run went on from itself, if it did. (Many of that one's environments lie in the new one,
/// too, and this run's kernel met only those that a declaration got into.) `None` where one of these got in without a check and isn't
/// right, or the kernel can't tell (FR103); and where somebody has an environment over other imported constants, which can lie in the snapshot,
/// too: whoever loads that knows of the headers' import alone ([`note_snapshot`]). `loaded`: the headers of the snapshot that the run was given.
/// (Nobody lets go of that one's import. Whoever goes on from it has it, and where the file's header is another by then nothing has.)
pub fn taken_over(
    headers: &[&KernelEnvironment],
    loaded: Option<[&KernelEnvironment; 2]>,
) -> Option<Vec<u8>> {
    crate::initialize();
    let imports = |of: &[&KernelEnvironment]| -> Vec<Imports> {
        of.iter().map(|env| Imports(env.obj().clone())).collect()
    };
    let its = imports(headers);
    let known = [its.clone(), imports(loaded.as_ref().map_or(&[], |l| l))].concat();
    if records::are_others(&known) {
        return None;
    }
    let over = its.iter().flat_map(|imports| {
        let all = records::over(&imports.imports_identity());
        all.into_iter()
            .map(move |own| Environment::of_records(imports.clone(), own))
    });
    let all: Vec<Environment> = over.collect();
    if !all.iter().all(open::is_right) {
        return None;
    }
    let done = &mut FxHashMap::default();
    let mut digests: FxHashSet<Digest> = all.iter().map(|env| env.own.digest(done)).collect();
    for before in its.iter().map(records::saved_over) {
        digests.extend(before.iter());
    }
    Some(digests.into_iter().flatten().collect())
}

/// The environments whose header's are `headers`, read from a snapshot whose seal is right (spec 043 FR25), were saved by a run that
/// `said` this of them ([`taken_over`]): the kernel believes no other one. `read`: what the snapshot's import read.
pub fn note_snapshot(headers: &[&KernelEnvironment], read: &Arc<ImportRead>, said: &[u8]) {
    let digests = said.as_chunks::<32>().0.iter().copied();
    let said: Arc<FxHashSet<Digest>> = Arc::new(digests.collect());
    for header in headers {
        records::note_import(header, read.clone(), said.clone());
    }
}

/// What the import read that gave the imported constants that `env` has (spec 014 FR105). An error unless `header` says just that now. (Who
/// goes by a header goes by this from then on: the header can say something else a moment later.)
pub fn import_of(
    env: &KernelEnvironment,
    header: &EnvironmentHeader,
) -> Result<Arc<ImportRead>, String> {
    let read = records::import_of(&Imports(env.obj().clone()), header);
    read.ok_or_else(|| records::OTHER_IMPORTS.to_owned())
}

/// An error unless `env` has the imported constants that `from` has (spec 014 FR105).
pub fn has_the_imports_of(env: &KernelEnvironment, from: &KernelEnvironment) -> Result<(), String> {
    let map = |env: &KernelEnvironment| Imports(env.obj().clone()).imports_identity();
    is_of_imports(map(env).ptr_eq(&map(from)))
}

/// An error unless the imported constants of an environment are its imports'.
fn is_of_imports(is_so: bool) -> Result<(), String> {
    is_so
        .then_some(())
        .ok_or_else(|| records::OTHER_IMPORTS.to_owned())
}

/// `Kernel.Environment.add env info` (Lean's private function): the constant put in without a check, as Lean's own code
/// does with an unsafe one it realized, and `--incr-load` with one that a command declared again. Where it comes `from`
/// another environment of the same import, by its name there, what got in there gets in here, whatever the object says by now, and is
/// open here if it's there.
pub fn add_constant(
    env: KernelEnvironment,
    info: ConstantInfo,
    from: Option<(&KernelEnvironment, &Name)>,
) -> KernelEnvironment {
    crate::initialize();
    match Environment::of(env.clone().into_obj()) {
        Ok(e) => {
            let there = from.and_then(|(from, n)| {
                let imports = Imports(from.obj().clone());
                // (what was checked over other imported constants isn't checked here)
                let is_same = imports.imports_identity().ptr_eq(&e.imports_identity());
                let own = is_same.then(|| records::of(&imports).ok()).flatten()?;
                crate::nbe_bridge::got_in(&Environment::of_records(imports, own), n)
            });
            let (read, open) = match there {
                Some(r) => (r.read(), r.open.clone()),
                None => crate::nbe_bridge::unchecked(&e, &info),
            };
            KernelEnvironment::from_obj(e.with(vec![(info, read)], open).into_obj())
        }
        // (the kernel says so when it is asked about that environment)
        Err(_) => insert(env, info),
    }
}

/// `env` without the constant `n`, which nothing that it has was made with: what a proof made for itself, which another proof in its place doesn't
/// make (spec 043 FR3). Whoever is left was checked, and all that a check asks for is in its command's recording: a command that asked for `n` and
/// didn't make it is elaborated again, and what it added isn't here.
pub fn without_constant(env: KernelEnvironment, n: &Name) -> KernelEnvironment {
    crate::initialize();
    let own = Environment::of(env.clone().into_obj()).map(|e| e.own().clone());
    let env = env.update_constants_unrecorded(|cs| cs.erase(n));
    // (else the kernel says so when it is asked about that environment)
    if let Ok(own) = own {
        records::note(&env, own.without(&crate::names::says(n)));
    }
    env
}

/// `env` with the constant `info`, which the kernel checked in another process: a REPL's pickle has none that it didn't (spec 034).
pub fn add_checked_before(env: KernelEnvironment, info: ConstantInfo) -> KernelEnvironment {
    crate::initialize();
    match Environment::of(env.clone().into_obj()) {
        Ok(e) => {
            let (read, _) = crate::nbe_bridge::unchecked(&e, &info);
            KernelEnvironment::from_obj(e.with(vec![(info, read)], None).into_obj())
        }
        Err(_) => insert(env, info),
    }
}
