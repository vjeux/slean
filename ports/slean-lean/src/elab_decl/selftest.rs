//! The differential test's entry points (crates/slean-elab-decl/tests/lean): each `@[extern
//! "l_SleanElabDecl_*"]` declaration there is a `native` `export!` entry here. The plain one runs
//! the generic port on the caller's dictionaries; the `Orig` one calls the generic compiled symbol
//! through an `import!` item, which reaches the port's generated entry (every port is on). The test
//! compares the two. No `unsafe`: the entries are `export!`'s generated glue.
//! spec 023 FR50.

use lean_obj::{LArray, Obj};
use lean_types::init::prelude::{Monad, MonadRef, Name, Syntax};
use lean_types::lean::elab::decl_modifiers::Modifiers;
use lean_types::lean::elab::mutual_inductive::InductiveView;
use lean_types::lean::environment::MonadEnv;
use lean_types::lean::exception::MonadError;

lean_obj::export! {
    native fn l_SleanElabDecl_isInductiveCommand(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>, stx: lean_types::init::prelude::Syntax) -> lean_obj::Obj = crate::elab_decl::mutual_inductive::is_inductive_command;
    native fn l_SleanElabDecl_isInductiveCommandOrig(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>, stx: lean_types::init::prelude::Syntax) -> lean_obj::Obj = crate::elab_decl::selftest::is_inductive_command_orig;
    native fn l_SleanElabDecl_isMutualInductive(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>, stx: lean_types::init::prelude::Syntax) -> lean_obj::Obj = crate::elab_decl::selftest::is_mutual_inductive_port;
    native fn l_SleanElabDecl_isMutualInductiveOrig(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>, stx: lean_types::init::prelude::Syntax) -> lean_obj::Obj = crate::elab_decl::selftest::is_mutual_inductive_orig;
    native fn l_SleanElabDecl_checkValidInductiveModifier(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, error: lean_types::lean::exception::MonadError<lean_obj::Obj>, modifiers: lean_types::lean::elab::decl_modifiers::Modifiers) -> lean_obj::Obj = crate::elab_decl::mutual_inductive::check_valid_inductive_modifier_generic;
    native fn l_SleanElabDecl_checkValidInductiveModifierOrig(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, error: lean_types::lean::exception::MonadError<lean_obj::Obj>, modifiers: lean_types::lean::elab::decl_modifiers::Modifiers) -> lean_obj::Obj = crate::elab_decl::selftest::check_valid_inductive_modifier_orig;
    native fn l_SleanElabDecl_checkValidCtorModifier(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, error: lean_types::lean::exception::MonadError<lean_obj::Obj>, modifiers: lean_types::lean::elab::decl_modifiers::Modifiers) -> lean_obj::Obj = crate::elab_decl::mutual_inductive::check_valid_ctor_modifier;
    native fn l_SleanElabDecl_checkValidCtorModifierOrig(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, error: lean_types::lean::exception::MonadError<lean_obj::Obj>, modifiers: lean_types::lean::elab::decl_modifiers::Modifiers) -> lean_obj::Obj = crate::elab_decl::selftest::check_valid_ctor_modifier_orig;
    native fn l_SleanElabDecl_withCtorRef(_m: _ O, _a: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, r: lean_types::init::prelude::MonadRef<lean_obj::Obj>, views: lean_obj::LArray<lean_types::lean::elab::mutual_inductive::InductiveView>, ctor_name: lean_types::init::prelude::Name, k: lean_obj::Obj) -> lean_obj::Obj = crate::elab_decl::mutual_inductive::with_ctor_ref_generic;
    native fn l_SleanElabDecl_withCtorRefOrig(_m: _ O, _a: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, r: lean_types::init::prelude::MonadRef<lean_obj::Obj>, views: lean_obj::LArray<lean_types::lean::elab::mutual_inductive::InductiveView>, ctor_name: lean_types::init::prelude::Name, k: lean_obj::Obj) -> lean_obj::Obj = crate::elab_decl::selftest::with_ctor_ref_orig;
    native fn l_SleanElabDecl_withTypeRef(_m: _ O, _a: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, r: lean_types::init::prelude::MonadRef<lean_obj::Obj>, view: lean_types::lean::elab::mutual_inductive::InductiveView, k: lean_obj::Obj) -> lean_obj::Obj = crate::elab_decl::mutual_inductive::inductive_view_with_type_ref;
    native fn l_SleanElabDecl_withTypeRefOrig(_m: _ O, _a: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, r: lean_types::init::prelude::MonadRef<lean_obj::Obj>, view: lean_types::lean::elab::mutual_inductive::InductiveView, k: lean_obj::Obj) -> lean_obj::Obj = crate::elab_decl::selftest::with_type_ref_orig;
    native fn l_SleanElabDecl_withViewTypeRef(_m: _ O, _a: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, r: lean_types::init::prelude::MonadRef<lean_obj::Obj>, views: lean_obj::LArray<lean_types::lean::elab::mutual_inductive::InductiveView>, k: lean_obj::Obj) -> lean_obj::Obj = crate::elab_decl::mutual_inductive::with_view_type_ref_generic;
    native fn l_SleanElabDecl_withViewTypeRefOrig(_m: _ O, _a: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, r: lean_types::init::prelude::MonadRef<lean_obj::Obj>, views: lean_obj::LArray<lean_types::lean::elab::mutual_inductive::InductiveView>, k: lean_obj::Obj) -> lean_obj::Obj = crate::elab_decl::selftest::with_view_type_ref_orig;
    native fn l_SleanElabDecl_elabTerminationHints(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, error: lean_types::lean::exception::MonadError<lean_obj::Obj>, stx: lean_types::init::prelude::TSyntax) -> lean_obj::Obj = crate::elab::pre_definition::termination_hint::elab_termination_hints_generic;
    native fn l_SleanElabDecl_elabTerminationHintsOrig(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, error: lean_types::lean::exception::MonadError<lean_obj::Obj>, stx: lean_types::init::prelude::TSyntax) -> lean_obj::Obj = crate::elab_decl::selftest::elab_termination_hints_orig;
    native fn l_SleanElabDecl_forallTelescope(_n: _ O, _a: _ O, control: lean_types::init::control::basic::MonadControlT<lean_obj::Obj, lean_obj::Obj>, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, perm: lean_obj::LArray<lean_types::Option<lean_obj::Nat>>, ty: lean_types::lean::expr::Expr, k: lean_obj::Obj) -> lean_obj::Obj = crate::elab::pre_definition::fixed_params::perm_forall_telescope_generic;
    native fn l_SleanElabDecl_forallTelescopeOrig(_n: _ O, _a: _ O, control: lean_types::init::control::basic::MonadControlT<lean_obj::Obj, lean_obj::Obj>, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, perm: lean_obj::LArray<lean_types::Option<lean_obj::Nat>>, ty: lean_types::lean::expr::Expr, k: lean_obj::Obj) -> lean_obj::Obj = crate::elab_decl::selftest::forall_telescope_orig;
}

/// `isInductiveCommand` through its generic symbol.
pub fn is_inductive_command_orig(monad: Monad<Obj>, env: MonadEnv<Obj>, stx: Syntax) -> Obj {
    crate::elab_decl::mutual_inductive::is_inductive_command(monad, env, stx)
}

/// `isMutualInductive`'s port, the syntax owned as the test passes it.
pub fn is_mutual_inductive_port(monad: Monad<Obj>, env: MonadEnv<Obj>, stx: Syntax) -> Obj {
    crate::elab_decl::mutual_inductive::is_mutual_inductive(monad, env, &stx)
}

/// `isMutualInductive` through its generic symbol.
pub fn is_mutual_inductive_orig(monad: Monad<Obj>, env: MonadEnv<Obj>, stx: Syntax) -> Obj {
    crate::elab_decl::mutual_inductive::is_mutual_inductive(monad, env, &stx)
}

/// `checkValidInductiveModifier` through its generic symbol.
pub fn check_valid_inductive_modifier_orig(
    monad: Monad<Obj>,
    error: MonadError<Obj>,
    modifiers: Modifiers,
) -> Obj {
    crate::elab_decl::mutual_inductive::check_valid_inductive_modifier_generic(
        monad, error, modifiers,
    )
}

/// `checkValidCtorModifier` through its generic symbol.
pub fn check_valid_ctor_modifier_orig(
    monad: Monad<Obj>,
    error: MonadError<Obj>,
    modifiers: Modifiers,
) -> Obj {
    crate::elab_decl::mutual_inductive::check_valid_ctor_modifier(monad, error, modifiers)
}

/// `withCtorRef` through its generic symbol.
pub fn with_ctor_ref_orig(
    monad: Monad<Obj>,
    r: MonadRef<Obj>,
    views: LArray<InductiveView>,
    ctor_name: Name,
    k: Obj,
) -> Obj {
    crate::elab_decl::mutual_inductive::with_ctor_ref_generic(monad, r, views, ctor_name, k)
}

/// `InductiveView.withTypeRef` through its generic symbol.
pub fn with_type_ref_orig(monad: Monad<Obj>, r: MonadRef<Obj>, view: InductiveView, k: Obj) -> Obj {
    crate::elab_decl::mutual_inductive::inductive_view_with_type_ref(monad, r, view, k)
}

/// `withViewTypeRef` through its generic symbol.
pub fn with_view_type_ref_orig(
    monad: Monad<Obj>,
    r: MonadRef<Obj>,
    views: LArray<InductiveView>,
    k: Obj,
) -> Obj {
    crate::elab_decl::mutual_inductive::with_view_type_ref_generic(monad, r, views, k)
}

/// The entry points, referenced from the binary so the linker keeps them.
pub fn probes() -> Vec<*const ()> {
    vec![
        l_SleanElabDecl_isInductiveCommand as *const (),
        l_SleanElabDecl_isInductiveCommandOrig as *const (),
        l_SleanElabDecl_isMutualInductive as *const (),
        l_SleanElabDecl_isMutualInductiveOrig as *const (),
        l_SleanElabDecl_checkValidInductiveModifier as *const (),
        l_SleanElabDecl_checkValidInductiveModifierOrig as *const (),
        l_SleanElabDecl_checkValidCtorModifier as *const (),
        l_SleanElabDecl_checkValidCtorModifierOrig as *const (),
        l_SleanElabDecl_withCtorRef as *const (),
        l_SleanElabDecl_withCtorRefOrig as *const (),
        l_SleanElabDecl_withTypeRef as *const (),
        l_SleanElabDecl_withTypeRefOrig as *const (),
        l_SleanElabDecl_withViewTypeRef as *const (),
        l_SleanElabDecl_withViewTypeRefOrig as *const (),
        l_SleanElabDecl_elabTerminationHints as *const (),
        l_SleanElabDecl_elabTerminationHintsOrig as *const (),
        l_SleanElabDecl_forallTelescope as *const (),
        l_SleanElabDecl_forallTelescopeOrig as *const (),
    ]
}

/// `elabTerminationHints` through its generic symbol.
pub fn elab_termination_hints_orig(
    monad: Monad<Obj>,
    error: MonadError<Obj>,
    stx: lean_types::init::prelude::TSyntax,
) -> Obj {
    crate::elab::pre_definition::termination_hint::elab_termination_hints_generic(monad, error, stx)
}

/// `FixedParamPerm.forallTelescope` through its generic symbol.
pub fn forall_telescope_orig(
    control: lean_types::init::control::basic::MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    perm: LArray<lean_types::Option<lean_obj::Nat>>,
    ty: lean_types::lean::expr::Expr,
    k: Obj,
) -> Obj {
    crate::elab::pre_definition::fixed_params::perm_forall_telescope_generic(
        control, monad, perm, ty, k,
    )
}
