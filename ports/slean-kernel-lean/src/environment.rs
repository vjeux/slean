//! The kernel environment over `Lean.Kernel.Environment` objects (`kernel/environment.cpp`
//! and `kernel/quot.cpp`'s `add_quot` of Lean v4.36.0).

use crate::exception::{KernelError, R, exception, other};
use crate::records::{self, Record, Records};
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfo, Declaration, DeclarationView, DefinitionSafety};
use lean_types::lean::environment::{KernelEnvironment, KernelEnvironmentApi as _};
use lean_types::prelude::*;
use slean_base::hash::Digest;
use slean_kernel::fingerprint::Fingerprint;
use slean_rt::containers::const_map::ConstMapExt as _;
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

    /// The constant that Lean's maps have for `n`, one of the environment's own as it is now: for what the kernel checks
    /// after it was made of it.
    pub(crate) fn as_lean_has(&self, n: &Name) -> R<ConstantInfo> {
        let found = self.object().constants_unrecorded().find_prime(n);
        found
            .cloned()
            .ok_or_else(|| KernelError::unknown_constant(self, n.obj()))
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
        Ok(Environment { imports, own })
    }
    pub(crate) fn into_obj(self) -> Obj {
        self.imports.0
    }
    pub(crate) fn own(&self) -> &Records {
        &self.own
    }

    /// `set_diag`.
    pub(crate) fn set_diag(&self, d: &Diagnostics) -> Environment {
        self.but(lean_kernel_set_diag(self.obj().clone(), d.0.clone()))
    }

    /// This environment as the object `o`, whose constants are the same.
    fn but(&self, o: Obj) -> Environment {
        Environment {
            imports: Imports(o),
            own: self.own.clone(),
        }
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
        imported.or_else(|| self.own.get(&name()).map(Found::Own))
    }

    /// `add(constant_info)` for each of `constants`, with what was read of it. The one way for a constant into an
    /// environment.
    pub(crate) fn with(&self, constants: Vec<(ConstantInfo, Fingerprint)>) -> Environment {
        let mut own = self.own.clone();
        let mut o = KernelEnvironment::from_obj(self.obj().clone());
        for (info, fingerprint) in constants {
            o = insert(o, info.clone());
            own = own.with(Record::new(info, fingerprint));
        }
        records::note(&o, own.clone());
        Environment {
            imports: Imports(o.into_obj()),
            own,
        }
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
pub struct TakenIn(Result<Environment, String>);

impl TakenIn {
    pub fn of(env: &KernelEnvironment) -> TakenIn {
        crate::initialize();
        let imports = Imports(env.obj().clone());
        TakenIn(match records::of(&imports) {
            Ok(own) => Ok(Environment { imports, own }),
            Err(n) => Err(records::never_got_in(&n)),
        })
    }

    /// Whether `info`, what Lean's map has for `n`, is the import's constant of that name or says now what got in under it;
    /// where it has none, whether none got in.
    pub fn has(&self, n: &Name, info: Option<&ConstantInfo>) -> bool {
        let Ok(env) = &self.0 else { return false };
        match (env.imported(n), info) {
            (Some(c), Some(info)) => c.obj().ptr_eq(info.obj()) && records::name_of(c) == n,
            (Some(_), None) => false,
            (None, info) => crate::nbe_bridge::says_what_got_in(env, n, info),
        }
    }

    fn env(&self) -> Result<&Environment, Vec<String>> {
        self.0.as_ref().map_err(|why| vec![why.clone()])
    }

    /// Unless `own`, what Lean's map has now, are the environment's own constants, all of them as they got in: what the kernel has to
    /// say of each that isn't.
    pub fn check_declared(&self, own: &[ConstantInfo]) -> Result<(), Vec<String>> {
        let own = own.iter().map(|c| ((), c));
        none_said(crate::nbe_bridge::written_otherwise(self.env()?, own, []).0)
    }

    /// The same of the module in `img`, whose files are about to be written: unless they hold the environment's own constants, all of
    /// them as they got in, each as it is or as a module shows it to its importers, and say of themselves what they are, in the numbers
    /// that Lean keeps beside its names, levels and terms and believes; and unless each says what `header` does.
    pub fn check_saved(
        &self,
        img: &slean_olean::image::Image,
        header: &slean_olean::agree::Header,
    ) -> Result<(), Vec<String>> {
        let isnt =
            |why: &dyn std::fmt::Display| vec![format!("the module isn't what was checked: {why}")];
        let wrong = |e| isnt(&e);
        let env = self.env()?;
        let (whole, shown) = crate::saved::constants(img).map_err(wrong)?;
        let (whole, shown) = (whole.iter(), shown.iter());
        let (whole, shown) = (whole.map(|(p, c)| (*p, c)), shown.map(|(p, c)| (*p, c)));
        let (otherwise, unfit) = crate::nbe_bridge::written_otherwise(env, whole, shown);
        none_said(otherwise)?;
        // (What the kernel's own terms can't hold was compared with all that its objects are made of, these numbers too.)
        let unfit = unfit.into_iter().collect();
        let parts = slean_olean::agree::each_part(img, &unfit).map_err(wrong)?;
        for part in &parts {
            if slean_olean::agree::Header::of(img, part).map_err(wrong)? != *header {
                return Err(isnt(&"its header, `module` and the imports, was changed"));
            }
        }
        Ok(())
    }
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

/// A snapshot of `--incr-load`, sealed by whoever saved it, lies `at` (spec 043 FR25): the constants of its environments
/// got in in the run that saved it.
pub fn note_snapshot(at: std::ops::Range<usize>) {
    records::note_snapshot(at);
}

/// `Kernel.Environment.add env info` (Lean's private function): the constant put in without a check, as Lean's own code
/// does with an unsafe one it realized, and `--incr-load` with one that a command declared again. Where it comes `from`
/// another environment, by its name there, what got in there gets in here, whatever the object says by now.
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
                let own = records::of(&imports).ok()?;
                crate::nbe_bridge::got_in(&Environment { imports, own }, n)
            });
            let read = there.unwrap_or_else(|| crate::nbe_bridge::fingerprint_of(&e, &info));
            KernelEnvironment::from_obj(e.with(vec![(info, read)]).into_obj())
        }
        // (the kernel says so when it is asked about that environment)
        Err(_) => insert(env, info),
    }
}
