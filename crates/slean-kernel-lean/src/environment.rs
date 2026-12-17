//! The kernel environment over `Lean.Kernel.Environment` objects (`kernel/environment.cpp`
//! and `kernel/quot.cpp`'s `add_quot` of Lean v4.36.0).

use crate::declaration::*;
use crate::exception::{KernelError, R, exception, other};
use crate::expr::*;
use crate::name::*;
use crate::obj::ObjExt as _;
use crate::obj::{Obj, list_head, list_is_nil, list_tail};
use lean_obj::Value as _;
use lean_types::lean::declaration::{
    ConstantInfo as LConstantInfo, Declaration as LDeclaration, DeclarationView,
};
use lean_types::prelude::*;

/// The constant an `Option ConstantInfo` holds, copied (`to_optional`).
fn some_info(o: &Obj) -> Option<ConstantInfo> {
    lean_types::Option::<LConstantInfo>::cast_ref(o)
        .get()
        .map(|c| ConstantInfo(c.as_obj().clone()))
}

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
pub struct Diagnostics(Obj);

impl Diagnostics {
    /// `record_unfold`.
    pub fn record_unfold(&mut self, decl_name: &Obj) {
        let old = std::mem::replace(&mut self.0, Obj::nil());
        self.0 = lean_kernel_record_unfold(old, decl_name.clone());
    }
    /// `Kernel.Diagnostics.isEnabled`.
    pub fn is_enabled(&self) -> bool {
        lean_kernel_diag_is_enabled(self.0.clone()) != 0
    }
}

/// `scoped_diagnostics`.
pub struct ScopedDiagnostics(Option<Diagnostics>);

impl ScopedDiagnostics {
    pub fn new(env: &Environment, collect: bool) -> ScopedDiagnostics {
        if collect {
            let d = env.get_diag();
            if d.is_enabled() {
                return ScopedDiagnostics(Some(Diagnostics(d.0.clone())));
            }
        }
        ScopedDiagnostics(None)
    }
    pub fn get(&mut self) -> Option<&mut Diagnostics> {
        self.0.as_mut()
    }
    /// `update`.
    pub fn update(&self, env: Environment) -> Environment {
        match &self.0 {
            Some(d) => env.set_diag(d),
            None => env,
        }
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
    pub fn obj(&self) -> &Obj {
        &self.0
    }
    pub fn into_obj(self) -> Obj {
        self.0
    }

    /// `get_diag`.
    pub fn get_diag(&self) -> Diagnostics {
        Diagnostics(lean_kernel_get_diag(self.0.clone()))
    }
    /// `set_diag`.
    pub fn set_diag(&self, d: &Diagnostics) -> Environment {
        Environment(lean_kernel_set_diag(self.0.clone(), d.0.clone()))
    }

    /// Whether kernel diagnostics are on in this environment (the checks then record unfoldings).
    pub fn diagnostics_enabled(&self) -> bool {
        self.get_diag().is_enabled()
    }

    /// The environment's index of its imports' constants (`const2ModIdx`), made once by the
    /// `importModules` (or `mkEmptyEnvironment`) the environment comes from and shared by every
    /// environment made from it by adding declarations: an identity of its imported constants
    /// (spec 014 FR15: the fast kernel keeps decoded imported constants only for one).
    pub fn imports_identity(&self) -> Obj {
        use lean_types::lean::environment::KernelEnvironmentApi as _;
        let k = <lean_types::lean::environment::KernelEnvironment as lean_obj::Value>::cast_ref(
            &self.0,
        );
        // spec 036 FR2: v4.37 removed `const2ModIdx` from `KernelEnvironment` (moved into
        // `ConstMap.map₁`); `header` is equally immutable across `addDecl`s of one import closure.

        lean_obj::Value::as_obj(k.const2_mod_idx()).clone()
    }

    /// `is_quot_initialized`: the environment's `quotInit` field, read in place. Through
    /// `lean_environment_quot_init` (owned) it took and dropped a reference to the multi-threaded
    /// environment, two atomic updates, at every recursor reduction (`reduce_recursor` asks it
    /// first): 0.6% of lean-bench core/grind's instructions.
    pub fn is_quot_initialized(&self) -> bool {
        use lean_types::lean::environment::KernelEnvironmentApi as _;
        let b = <lean_types::lean::environment::KernelEnvironment as lean_obj::Value>::cast_ref(
            &self.0,
        )
        .quot_init();
        if crate::spec::recording() {
            crate::spec::record_quot(b);
        }
        b
    }
    fn mark_quot_initialized(&mut self) {
        let old = std::mem::replace(&mut self.0, Obj::nil());
        self.0 = lean_environment_mark_quot_init(old);
    }

    /// `find`.
    pub fn find(&self, n: &Obj) -> Option<ConstantInfo> {
        let r = some_info(&lean_environment_find(self.0.clone(), n.clone()));
        if crate::spec::recording() {
            crate::spec::record_find(n, r.as_ref().map(|i| &i.0));
        }
        r
    }

    /// `get`.
    pub fn get(&self, n: &Obj) -> R<ConstantInfo> {
        let Some(r) = some_info(&lean_environment_find(self.0.clone(), n.clone())) else {
            if crate::spec::recording() {
                crate::spec::record_find(n, None);
            }
            return Err(KernelError::unknown_constant(self, n));
        };
        if crate::spec::recording() {
            crate::spec::record_find(n, Some(&r.0));
        }
        Ok(r)
    }

    /// `add_core`.
    pub fn add_core(&mut self, info: &ConstantInfo) {
        let old = std::mem::replace(&mut self.0, Obj::nil());
        self.0 = lean_environment_add(old, info.0.clone());
    }

    /// `add(constant_info)`.
    pub fn add_info(&self, info: &ConstantInfo) -> Environment {
        Environment(lean_environment_add(self.0.clone(), info.0.clone()))
    }

    /// `add(declaration, false)`: `d` added without checking, as Lean's kernel's `add_axiom` ...
    /// `add_mutual` add it with `check` false (a mutual block's own shape is checked all the same).
    /// An inductive block and the quotient package, which Lean's kernel checks and generates the
    /// constants of either way, are slean-kernel's ([`crate::nbe_bridge::add_unchecked`]).
    pub fn add_unchecked(&self, d: &Obj) -> R<Environment> {
        match decl_kind(d) {
            DeclKind::MutualDefinition => self.add_mutual_unchecked(d),
            DeclKind::Quot | DeclKind::Inductive => Err(exception(
                "an inductive block or the quotient package is added by slean-kernel",
            )),
            _ => Ok(self.add_info(&ConstantInfo::of_declaration(d))),
        }
    }

    /// `add_mutual(d, false)`: the block's members added, after the checks of its shape Lean's
    /// kernel makes either way.
    fn add_mutual_unchecked(&self, d: &Obj) -> R<Environment> {
        let DeclarationView::MutualDefnDecl { defns } = LDeclaration::cast_ref(d).view() else {
            unreachable!("a mutual definition block")
        };
        let Some(first) = defns.iter().next() else {
            return Err(other(self, "invalid empty mutual definition"));
        };
        if Val(first.as_obj()).get_safety() == DefinitionSafety::Safe {
            return Err(other(
                self,
                "invalid mutual definition, declaration is not tagged as unsafe/partial",
            ));
        }
        let mut new_env = self.clone();
        for v in defns.iter() {
            new_env.add_core(&ConstantInfo::of_definition_val(v.as_obj()));
        }
        Ok(new_env)
    }

    pub(crate) fn mark_quot_initialized_pub(&mut self) {
        self.mark_quot_initialized()
    }
}

/// `names` equality (`operator!=` on `list_ref<name>`): element-wise.
pub fn names_eq(a: &Obj, b: &Obj) -> bool {
    let (mut a, mut b) = (a, b);
    loop {
        match (list_is_nil(a), list_is_nil(b)) {
            (true, true) => return true,
            (false, false) => {
                if !a.ptr_eq(b) && !name_eq(list_head(a), list_head(b)) {
                    return false;
                }
                if a.ptr_eq(b) {
                    return true;
                }
                a = list_tail(a);
                b = list_tail(b);
            }
            _ => return false,
        }
    }
}

/// `check_no_metavar_no_fvar`.
pub fn check_no_metavar_no_fvar(env: &Environment, n: &Obj, e: &Obj) -> R<()> {
    if has_mvar(e) {
        return Err(KernelError::declaration_has_metavars(env, n, e));
    }
    if has_fvar(e) {
        return Err(KernelError::declaration_has_free_vars(env, n, e));
    }
    Ok(())
}

/// `check_no_loose_bvars` (v4.37's environment.cpp; the type checker's own check before then).
pub fn check_no_loose_bvars(env: &Environment, e: &Obj) -> R<()> {
    if has_loose_bvars(e) {
        return Err(crate::exception::other(
            env,
            "type checker does not support loose bound variables, replace them with free variables before invoking it",
        ));
    }
    Ok(())
}
