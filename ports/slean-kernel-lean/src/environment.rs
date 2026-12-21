//! The kernel environment over `Lean.Kernel.Environment` objects (`kernel/environment.cpp`
//! and `kernel/quot.cpp`'s `add_quot` of Lean v4.36.0).

use crate::exception::{KernelError, R, exception, other};
use lean_obj::{Obj, Value as _};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantInfo, Declaration, DeclarationView, DefinitionSafety, DefinitionVal,
};
use lean_types::lean::environment::{KernelEnvironment, KernelEnvironmentApi as _};
use lean_types::prelude::*;

lean_obj::import! {
    fn lean_environment_add(env: Obj, info: Obj) -> Obj = "lean_environment_add";
    fn lean_environment_find(env: Obj, n: Obj) -> Obj = "lean_environment_find";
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

/// `environment`.
#[derive(Clone)]
pub struct Environment(Obj);

impl Environment {
    /// Wraps a `Kernel.Environment` object (owned).
    pub fn from_obj(o: Obj) -> Environment {
        Environment(o)
    }
    pub(crate) fn obj(&self) -> &Obj {
        &self.0
    }
    pub(crate) fn into_obj(self) -> Obj {
        self.0
    }

    /// `get_diag`.
    pub(crate) fn get_diag(&self) -> Diagnostics {
        Diagnostics(lean_kernel_get_diag(self.0.clone()))
    }
    /// `set_diag`.
    pub(crate) fn set_diag(&self, d: &Diagnostics) -> Environment {
        Environment(lean_kernel_set_diag(self.0.clone(), d.0.clone()))
    }

    /// Whether kernel diagnostics are on in this environment (the checks then record unfoldings).
    pub(crate) fn diagnostics_enabled(&self) -> bool {
        self.get_diag().is_enabled()
    }

    /// The environment's immutable imported-constants map (`constants.map₁`), made once by the
    /// `importModules` (or `mkEmptyEnvironment`) the environment comes from and shared by every
    /// environment made from it by adding declarations: an identity of its imported constants
    /// (spec 014 FR15, FR41).
    pub(crate) fn imports_identity(&self) -> Obj {
        use slean_rt::containers::const_map::ConstMapExt as _;
        KernelEnvironment::cast_ref(&self.0)
            .constants()
            .imported_obj()
            .clone()
    }

    /// The environment's immutable header object (`header`), which distinguishes environments that
    /// changed module metadata (e.g. `setMainModule`) even when sharing the same base imports.
    pub(crate) fn header_identity(&self) -> Obj {
        KernelEnvironment::cast_ref(&self.0)
            .header()
            .as_obj()
            .clone()
    }

    /// Whether `ci` is literally the immutable imported constant for `n` in `constants.map₁`
    /// (not a local `map₂` declaration, even if `Runtime.markPersistent` set `rc() == 0`).
    pub(crate) fn is_imported_const(&self, n: &Name, ci: &ConstantInfo) -> bool {
        use slean_rt::containers::const_map::ConstMapExt as _;
        KernelEnvironment::cast_ref(&self.0)
            .constants()
            .imported_get(n)
            .is_some_and(|imp| imp.obj().ptr_eq(ci.obj()))
    }

    /// `is_quot_initialized`: the environment's `quotInit` field, read in place. Through
    /// `lean_environment_quot_init` (owned) it took and dropped a reference to the multi-threaded
    /// environment, two atomic updates, at every recursor reduction (`reduce_recursor` asks it
    /// first): 0.6% of lean-bench core/grind's instructions.
    pub(crate) fn is_quot_initialized(&self) -> bool {
        let b = KernelEnvironment::cast_ref(&self.0).quot_init();
        if crate::spec::recording() {
            crate::spec::record_quot(b);
        }
        b
    }
    fn mark_quot_initialized(&mut self) {
        let old = std::mem::replace(&mut self.0, Obj::boxed(0));
        self.0 = lean_environment_mark_quot_init(old);
    }

    /// `find`.
    pub(crate) fn find(&self, n: &Name) -> Option<ConstantInfo> {
        let r = self.lookup(n);
        if crate::spec::recording() {
            crate::spec::record_find(n, r.as_ref().map(|i| i.obj()));
        }
        r
    }

    /// `get`.
    pub(crate) fn get(&self, n: &Name) -> R<ConstantInfo> {
        let Some(r) = self.lookup(n) else {
            if crate::spec::recording() {
                crate::spec::record_find(n, None);
            }
            return Err(KernelError::unknown_constant(self, n.obj()));
        };
        if crate::spec::recording() {
            crate::spec::record_find(n, Some(r.obj()));
        }
        Ok(r)
    }

    /// The constant `lean_environment_find` answers, copied, its `Option` cell released
    /// (`to_optional`).
    fn lookup(&self, n: &Name) -> Option<ConstantInfo> {
        let o = lean_environment_find(self.0.clone(), n.obj().clone());
        lean_types::Option::<ConstantInfo>::cast_ref(&o)
            .get()
            .cloned()
    }

    /// `add_core`.
    fn add_core(&mut self, info: &ConstantInfo) {
        let old = std::mem::replace(&mut self.0, Obj::boxed(0));
        self.0 = lean_environment_add(old, info.obj().clone());
    }

    /// A constant a checked inductive block or quotient package generated (spec 014 FR9), with
    /// the check's acceptance (spec 014 FR80).
    pub(crate) fn add_generated(
        &mut self,
        info: &ConstantInfo,
        _accepted: &slean_kernel::Accepted,
    ) {
        self.add_core(info);
    }

    /// A constant for a kernel exception's environment alone (spec 014 FR31): Lean's exception
    /// holds the environment at the rejection, where the names it prints are resolved. Never
    /// the environment a check returns.
    pub(crate) fn add_for_exception(&mut self, info: &ConstantInfo) {
        self.add_core(info);
    }

    /// `add(constant_info)`.
    pub(crate) fn add_info(&self, info: &ConstantInfo) -> Environment {
        Environment(lean_environment_add(self.0.clone(), info.obj().clone()))
    }

    /// `add(declaration, check)` for a declaration slean-kernel's check accepted: the check's
    /// acceptance, which only slean-kernel makes (spec 014 FR80), is what lets it in.
    pub(crate) fn add_checked(
        &self,
        d: &Declaration,
        _accepted: slean_kernel::Accepted,
    ) -> R<Environment> {
        self.add_declaration(d)
    }

    /// `add(declaration, false)`, for one of the additions without a check (spec 014 FR80):
    /// `addDeclWithoutChecking` ([`crate::ffi::WithoutChecking`]) or a speculative environment
    /// ([`crate::spec::Pending`]), which only their modules make.
    pub(crate) fn add_unchecked(&self, d: &Declaration, _why: impl Unchecked) -> R<Environment> {
        self.add_declaration(d)
    }

    /// `d` with the declaration added, for a kernel exception's environment alone (spec 014
    /// FR31): Lean's exception for a value checked with its own declaration visible holds that
    /// environment. Never the environment a check returns.
    pub(crate) fn with_declaration_for_exception(&self, d: &Declaration) -> R<Environment> {
        self.add_declaration(d)
    }

    /// `add(declaration, false)`: `d` added without checking, as Lean's kernel's `add_axiom` ...
    /// `add_mutual` add it with `check` false (a mutual block's own shape is checked all the same).
    /// An inductive block and the quotient package, which Lean's kernel checks and generates the
    /// constants of either way, are slean-kernel's ([`crate::nbe_bridge::add_unchecked`]).
    fn add_declaration(&self, d: &Declaration) -> R<Environment> {
        match d.view() {
            DeclarationView::MutualDefnDecl { defns } => self.add_mutual_unchecked(defns),
            DeclarationView::QuotDecl | DeclarationView::InductDecl { .. } => Err(exception(
                "an inductive block or the quotient package is added by slean-kernel",
            )),
            // `constant_info(declaration)`: an axiom's, definition's, theorem's or opaque
            // constant's declaration is its constant info (the constructor tags agree).
            _ => Ok(self.add_info(lean_obj::retype_ref(d))),
        }
    }

    /// `add_mutual(d, false)`: the block's members added, after the checks of its shape Lean's
    /// kernel makes either way.
    fn add_mutual_unchecked(&self, defns: &List<DefinitionVal>) -> R<Environment> {
        let Some(first) = defns.iter().next() else {
            return Err(other(self, "invalid empty mutual definition"));
        };
        if first.safety() == DefinitionSafety::Safe {
            return Err(other(
                self,
                "invalid mutual definition, declaration is not tagged as unsafe/partial",
            ));
        }
        let mut new_env = self.clone();
        for v in defns.iter() {
            new_env.add_core(&ConstantInfo::defn_info(v.clone()));
        }
        Ok(new_env)
    }

    pub(crate) fn mark_quot_initialized_pub(&mut self) {
        self.mark_quot_initialized()
    }
}

/// `names` equality (`operator!=` on `list_ref<name>`): element-wise, a shared tail equal.
pub(crate) fn names_eq(a: &List<Name>, b: &List<Name>) -> bool {
    use lean_types::containers::ListView;
    let (mut a, mut b) = (a, b);
    loop {
        if a.ptr_eq(b) {
            return true;
        }
        match (a.view(), b.view()) {
            (ListView::Cons { head: x, tail: s }, ListView::Cons { head: y, tail: t }) => {
                if x != y {
                    return false;
                }
                a = s;
                b = t;
            }
            (ListView::Nil, ListView::Nil) => return true,
            _ => return false,
        }
    }
}

/// Why a declaration is added without a check (spec 014 FR80): a reason only the module that adds
/// one makes, so that no check's verdict turns into an unchecked addition.
pub(crate) trait Unchecked {}
