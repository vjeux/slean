//! The kernel environment over `Lean.Kernel.Environment` objects (`kernel/environment.cpp`
//! and `kernel/quot.cpp`'s `add_quot` of Lean v4.36.0).

use crate::declaration::*;
use crate::exception::{KernelError, R, exception, other};
use crate::expr::*;
use crate::name::*;
use crate::obj::ObjExt as _;
use crate::obj::{Obj, list_head, list_is_nil, list_iter, list_tail};
use crate::sharecommon::ShareCommonPersistent;
use crate::type_checker::TypeChecker;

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
        slean_version::if_else_ge_4_37!({
            lean_obj::Value::as_obj(k.header()).clone()
        } else {
            lean_obj::Value::as_obj(k.const2_mod_idx()).clone()
        })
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
        let o = lean_environment_find(self.0.clone(), n.clone());
        let r = if o.is_scalar() {
            None
        } else {
            Some(ConstantInfo(o.field(0).clone()))
        };
        if crate::spec::recording() {
            crate::spec::record_find(n, r.as_ref().map(|i| &i.0));
        }
        r
    }

    /// `get`.
    pub fn get(&self, n: &Obj) -> R<ConstantInfo> {
        let o = lean_environment_find(self.0.clone(), n.clone());
        if o.is_scalar() {
            if crate::spec::recording() {
                crate::spec::record_find(n, None);
            }
            return Err(KernelError::unknown_constant(self, n));
        }
        let o = o;
        let r = ConstantInfo(o.field(0).clone());
        drop(o);
        if crate::spec::recording() {
            crate::spec::record_find(n, Some(&r.0));
        }
        Ok(r)
    }

    fn check_name(&self, n: &Obj) -> R<()> {
        if self.find(n).is_some() {
            return Err(KernelError::already_declared(self, n));
        }
        Ok(())
    }

    fn check_duplicated_univ_params(&self, ls: &Obj) -> R<()> {
        let mut ls = ls.clone();
        while !list_is_nil(&ls) {
            let p = list_head(&ls).clone();
            ls = list_tail(&ls).clone();
            if list_iter(&ls).any(|q| name_eq(q, &p)) {
                return Err(other(
                    self,
                    &format!(
                        "failed to add declaration to environment, duplicate universe level parameter: '{}'",
                        name_to_string(&p)
                    ),
                ));
            }
        }
        Ok(())
    }

    fn check_constant_val(&self, v: ConstantVal<'_>, checker: &mut TypeChecker<'_>) -> R<()> {
        self.check_name(v.get_name())?;
        self.check_duplicated_univ_params(v.get_lparams())?;
        check_no_metavar_no_fvar(self, v.get_name(), v.get_type())?;
        let sort = checker.check(v.get_type(), v.get_lparams())?;
        checker.ensure_sort(&sort, v.get_type())?;
        Ok(())
    }

    fn check_constant_val_new(
        &self,
        v: ConstantVal<'_>,
        diag: Option<&mut Diagnostics>,
        ds: DefinitionSafety,
    ) -> R<()> {
        let mut checker = TypeChecker::new_empty(self, diag, ds);
        self.check_constant_val(v, &mut checker)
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

    /// The checks `add_axiom(d, true)` makes before adding `d`.
    fn check_axiom(&self, d: &Obj, diag: Option<&mut Diagnostics>) -> R<()> {
        let v = decl_val(d);
        self.check_constant_val_new(
            v.to_constant_val(),
            diag,
            if !decl_is_unsafe(d) {
                DefinitionSafety::Safe
            } else {
                DefinitionSafety::Unsafe
            },
        )
    }

    fn add_axiom(&self, d: &Obj, check: bool) -> R<Environment> {
        let mut diag = ScopedDiagnostics::new(self, check);
        if check {
            self.check_axiom(d, diag.get())?;
        }
        let info = ConstantInfo::of_declaration(d);
        Ok(diag.update(self.add_info(&info)))
    }

    /// The checks `add_definition(d, true)` makes before adding `d`, a definition that is not
    /// unsafe (safe or partial: both are checked before they are added).
    fn check_definition(&self, d: &Obj, diag: Option<&mut Diagnostics>) -> R<()> {
        let v = decl_val(d);
        let mut checker = TypeChecker::new_empty(self, diag, DefinitionSafety::Safe);
        self.check_constant_val(v.to_constant_val(), &mut checker)?;
        check_no_metavar_no_fvar(self, v.get_name(), v.get_value())?;
        let val_type = checker.check(v.get_value(), v.get_lparams())?;
        if !checker.is_def_eq(&val_type, v.get_type())? {
            return Err(KernelError::definition_type_mismatch(self, d, &val_type));
        }
        Ok(())
    }

    fn add_definition(&self, d: &Obj, check: bool) -> R<Environment> {
        let mut diag = ScopedDiagnostics::new(self, check);
        let v = decl_val(d);
        if v.get_safety() == DefinitionSafety::Unsafe {
            if check {
                let mut checker =
                    TypeChecker::new_empty(self, diag.get(), DefinitionSafety::Unsafe);
                self.check_constant_val(v.to_constant_val(), &mut checker)?;
            }
            let new_env = self.add_info(&ConstantInfo::of_declaration(d));
            if check {
                let mut checker =
                    TypeChecker::new_empty(&new_env, diag.get(), DefinitionSafety::Unsafe);
                check_no_metavar_no_fvar(&new_env, v.get_name(), v.get_value())?;
                let val_type = checker.check(v.get_value(), v.get_lparams())?;
                if !checker.is_def_eq(&val_type, v.get_type())? {
                    return Err(KernelError::definition_type_mismatch(
                        &new_env, d, &val_type,
                    ));
                }
            }
            Ok(diag.update(new_env))
        } else {
            if check {
                self.check_definition(d, diag.get())?;
            }
            Ok(diag.update(self.add_info(&ConstantInfo::of_declaration(d))))
        }
    }

    /// The checks `add_theorem(d, true)` makes before adding `d`.
    fn check_theorem(&self, d: &Obj, diag: Option<&mut Diagnostics>) -> R<()> {
        let v = decl_val(d);
        let mut checker = TypeChecker::new_empty(self, diag, DefinitionSafety::Safe);
        let mut share = ShareCommonPersistent::new();
        let val = share.share(v.get_value());
        let ty = share.share(v.get_type());
        share.release_tables();

        self.check_constant_val(v.to_constant_val(), &mut checker)?;
        if !checker.is_prop(&ty)? {
            return Err(KernelError::theorem_type_is_not_prop(
                self,
                v.get_name(),
                &ty,
            ));
        }
        check_no_metavar_no_fvar(self, v.get_name(), &val)?;
        let val_type = checker.check(&val, v.get_lparams())?;
        if !checker.is_def_eq(&val_type, &ty)? {
            return Err(KernelError::definition_type_mismatch(self, d, &val_type));
        }
        // C++ destroys `val_type`, `type`, `val`, `share`, then `checker`.
        drop(val_type);
        drop(ty);
        drop(val);
        drop(share);
        drop(checker);
        Ok(())
    }

    fn add_theorem(&self, d: &Obj, check: bool) -> R<Environment> {
        let mut diag = ScopedDiagnostics::new(self, check);
        if check {
            self.check_theorem(d, diag.get())?;
        }
        Ok(diag.update(self.add_info(&ConstantInfo::of_declaration(d))))
    }

    /// The checks `add_opaque(d, true)` makes before adding `d`.
    fn check_opaque(&self, d: &Obj, diag: Option<&mut Diagnostics>) -> R<()> {
        let v = decl_val(d);
        let mut checker = TypeChecker::new_empty(self, diag, DefinitionSafety::Safe);
        self.check_constant_val(v.to_constant_val(), &mut checker)?;
        check_no_metavar_no_fvar(self, v.get_name(), v.get_value())?;
        let val_type = checker.check(v.get_value(), v.get_lparams())?;
        if !checker.is_def_eq(&val_type, v.get_type())? {
            return Err(KernelError::definition_type_mismatch(self, d, &val_type));
        }
        Ok(())
    }

    fn add_opaque(&self, d: &Obj, check: bool) -> R<Environment> {
        let mut diag = ScopedDiagnostics::new(self, check);
        if check {
            self.check_opaque(d, diag.get())?;
        }
        Ok(diag.update(self.add_info(&ConstantInfo::of_declaration(d))))
    }

    /// spec 013 FR9: the checks `add(d, true)` makes before it adds `d`, without adding it, for
    /// the declarations the kernel checks before adding them (axioms, definitions that are not
    /// unsafe, theorems, opaque constants); `None` for the others. Without diagnostics: the
    /// speculative checks run only when they are off.
    pub(crate) fn check_before_add(&self, d: &Obj) -> Option<R<()>> {
        Some(match decl_kind(d) {
            DeclKind::Axiom => self.check_axiom(d, None),
            DeclKind::Definition if decl_val(d).get_safety() != DefinitionSafety::Unsafe => {
                self.check_definition(d, None)
            }
            DeclKind::Theorem => self.check_theorem(d, None),
            DeclKind::Opaque => self.check_opaque(d, None),
            _ => return None,
        })
    }

    fn add_mutual(&self, d: &Obj, check: bool) -> R<Environment> {
        let mut diag = ScopedDiagnostics::new(self, check);
        let vs = d.field(0);
        if list_is_nil(vs) {
            return Err(other(self, "invalid empty mutual definition"));
        }
        let safety = Val(list_head(vs)).get_safety();
        if safety == DefinitionSafety::Safe {
            return Err(other(
                self,
                "invalid mutual definition, declaration is not tagged as unsafe/partial",
            ));
        }
        let lparams = Val(list_head(vs)).get_lparams();
        if check {
            let mut checker = TypeChecker::new_empty(self, diag.get(), safety);
            let mut found: Vec<Obj> = Vec::new();
            for v in list_iter(vs) {
                let v = Val(v);
                if v.get_safety() != safety {
                    return Err(other(
                        self,
                        "invalid mutual definition, declarations must have the same safety annotation",
                    ));
                }
                if !names_eq(v.get_lparams(), lparams) {
                    return Err(other(
                        self,
                        "invalid mutual definition, declarations must have the same universe level parameters",
                    ));
                }
                if found.iter().any(|n| name_eq(n, v.get_name())) {
                    return Err(other(
                        self,
                        &format!(
                            "invalid mutual definition, duplicate declaration name '{}'",
                            name_to_string(v.get_name())
                        ),
                    ));
                }
                found.push(v.get_name().clone());
                self.check_constant_val(v.to_constant_val(), &mut checker)?;
            }
        }
        let mut new_env = self.clone();
        for v in list_iter(vs) {
            new_env.add_core(&ConstantInfo::of_definition_val(v));
        }
        if check {
            let mut checker = TypeChecker::new_empty(&new_env, diag.get(), safety);
            for v in list_iter(vs) {
                let v = Val(v);
                check_no_metavar_no_fvar(&new_env, v.get_name(), v.get_value())?;
                let val_type = checker.check(v.get_value(), v.get_lparams())?;
                if !checker.is_def_eq(&val_type, v.get_type())? {
                    return Err(KernelError::definition_type_mismatch(
                        &new_env, d, &val_type,
                    ));
                }
            }
        }
        Ok(diag.update(new_env))
    }

    /// `add(declaration, check)`.
    pub fn add(&self, d: &Obj, check: bool) -> R<Environment> {
        match decl_kind(d) {
            DeclKind::Axiom => self.add_axiom(d, check),
            DeclKind::Definition => self.add_definition(d, check),
            DeclKind::Theorem => self.add_theorem(d, check),
            DeclKind::Opaque => self.add_opaque(d, check),
            DeclKind::MutualDefinition => self.add_mutual(d, check),
            DeclKind::Quot => self.add_quot(),
            DeclKind::Inductive => crate::inductive::add_inductive(self, d),
        }
    }

    /// `add_quot` (`kernel/quot.cpp`).
    fn add_quot(&self) -> R<Environment> {
        crate::quot::add_quot(self)
    }

    /// `environment::check_name`, for `add_quot` and `add_inductive`.
    pub(crate) fn check_name_pub(&self, n: &Obj) -> R<()> {
        self.check_name(n)
    }
    pub(crate) fn check_duplicated_univ_params_pub(&self, ls: &Obj) -> R<()> {
        self.check_duplicated_univ_params(ls)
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

/// A plain C++ `exception` with a message.
pub(crate) fn plain(msg: &str) -> Box<KernelError> {
    exception(msg)
}
