//! Lean v4.37.0's `src/Lean/Meta/CongrTheorems.lean` (Copyright Microsoft Corporation, Apache 2.0) by its names, for Lean's own
//! code and the ports. The engine makes the theorems and says what each argument is in them
//! (`slean_meta_arena::congr_theorems`): a call asks it one question. Here is what goes by the names that a constant's
//! theorems are kept under.

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use lean_types::lean::meta::basic::FunInfo;
use lean_types::lean::meta::congr_theorems::{CongrArgKind, CongrTheorem};

/// `Array CongrArgKind`
type Kinds = LArray<lean_types::Boxed<CongrArgKind>>;

/// `mkHCongrWithArity f n`.
#[lean_obj::lean_export("Lean.Meta.mkHCongrWithArity", boxed)]
pub fn mk_hcongr_with_arity(m: &mut MetaM<'_>, f: Expr, n: Nat) -> MetaResult<CongrTheorem> {
    crate::meta::arena::mk_hcongr_with_arity(m, &f, n)
}

/// `mkHCongr f`.
#[lean_obj::lean_export("Lean.Meta.mkHCongr", boxed)]
pub fn mk_hcongr(m: &mut MetaM<'_>, f: Expr) -> MetaResult<CongrTheorem> {
    let info = crate::meta::fun_info::get_fun_info(m, &f, None)?;
    mk_hcongr_with_arity(m, f, Nat::small(info.param_info().len()))
}

/// `getCongrSimpKinds f info`.
#[lean_obj::lean_export("Lean.Meta.getCongrSimpKinds", boxed)]
pub fn get_congr_simp_kinds(m: &mut MetaM<'_>, f: Expr, info: &FunInfo) -> MetaResult<Kinds> {
    crate::meta::arena::congr_simp_kinds(m, &f, info)
}

/// `getCongrSimpKindsForArgZero info`.
pub fn get_congr_simp_kinds_for_arg_zero(info: &FunInfo) -> Kinds {
    crate::meta::arena::congr_simp_kinds_for_arg_zero(info)
}

/// `mkCongrSimpCore? f info kinds subsingletonInstImplicitRhs`: the theorem for `simp` with these kinds, or, where one of
/// them casts and there is none, with those fixed.
pub fn mk_congr_simp_core_q(
    m: &mut MetaM<'_>,
    f: &Expr,
    info: &FunInfo,
    kinds: &Kinds,
    subsingleton_inst_implicit_rhs: bool,
) -> MetaResult<Option<CongrTheorem>> {
    crate::meta::arena::mk_congr_simp_core(m, f, info, kinds, subsingleton_inst_implicit_rhs)
}

/// The `n` of `hcongr_<n>` (`(s.drop 7).toNat?`), of any size, with `_` between its digits.
pub fn hcongr_arity_q(s: &str) -> Option<Nat> {
    slean_init::core_data::init::data::string::slice::str_to_nat_q(s.strip_prefix("hcongr_")?)
}

/// `isHCongrReservedNameSuffix s`: `s` is `hcongr_<n>`.
pub fn is_hcongr_reserved_name_suffix(s: &str) -> bool {
    hcongr_arity_q(s).is_some()
}

/// `mkCongrSimp? f subsingletonInstImplicitRhs maxArgs?`: `mkCongrSimpCore?` over the
/// instantiated, annotation-free function's info and congruence kinds.
pub fn mk_congr_simp_q(
    m: &mut MetaM<'_>,
    f: Expr,
    subsingleton_inst_implicit_rhs: bool,
    max_args: Option<Nat>,
) -> MetaResult<Option<CongrTheorem>> {
    let f = crate::data::vocab::expr2::cleanup_annotations(m.instantiate_mvars(f));
    let info = crate::meta::fun_info::get_fun_info(m, &f, max_args)?;
    let kinds = get_congr_simp_kinds(m, f.clone(), &info)?;
    mk_congr_simp_core_q(m, &f, &info, &kinds, subsingleton_inst_implicit_rhs)
}

names! {
    C_CONGR_THM = "congr.thm";
}

/// `unreachable!` in the declaration `decl`: its panic, then `default` in `MetaM`, which throws.
fn congr_unreachable<T>(decl: &str, line: u64, col: u64) -> MetaResult<T> {
    use lean_types::init::prelude::InhabitedApi as _;
    let default = crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
        .get()
        .default()
        .clone();
    let module = "Lean.Meta.CongrTheorems";
    Err(crate::data::panic::unreachable_at(
        default, module, decl, line, col,
    ))
}

/// The congruence theorem stored under the reserved name `thm_name` (realized first when not on
/// the current branch): its proof at `levels`, its type and its recorded argument kinds.
fn congr_theorem_for_reserved_name(
    m: &mut MetaM<'_>,
    thm_name: &Name,
    levels: lean_types::List<lean_types::lean::level::Level>,
    decl: &str,
    line: u64,
) -> MetaResult<Option<CongrTheorem>> {
    use lean_types::lean::env_extension::MapDeclarationExtensionApi as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    if !crate::env::environment::contains_on_branch(&m.env(), thm_name) {
        crate::meta::reserved_name_action::execute_reserved_name_action(
            m.inner_mut(),
            thm_name.clone(),
        )?;
    }
    let proof = Expr::r#const(thm_name.clone(), levels);
    let ty = m.infer_type(proof.clone())?;
    let ext = crate::lean_globals::lean::meta::congr_theorems::CONGR_KINDS_EXT.get();
    let async_mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let inhabited = lean_types::init::prelude::Inhabited::mk(LArray::new());
    // v4.37's compiled `MapDeclarationExtension.find?` borrows the `Inhabited` instance.
    let kinds = crate::env::env_extension::map_find(
        &inhabited,
        ext,
        m.env(),
        thm_name.clone(),
        &async_mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    );
    let Some(arg_kinds) = kinds.get().cloned() else {
        return congr_unreachable(decl, line, 8);
    };
    Ok(Some(CongrTheorem::mk(ty, proof, arg_kinds)))
}

/// `mkHCongrWithArityForConst? declName levels numArgs`: the reserved `hcongr_<numArgs>`
/// theorem of `declName`; none when anything fails.
pub fn mk_h_congr_with_arity_for_const_q(
    m: &mut MetaM<'_>,
    decl_name: Name,
    levels: lean_types::List<lean_types::lean::level::Level>,
    num_args: &Nat,
) -> MetaResult<Option<CongrTheorem>> {
    let thm_name = Name::str(
        decl_name,
        lean_obj::LString::new(&format!("hcongr_{num_args}")),
    );
    lean_obj::except::try_catch(
        m,
        |m| {
            congr_theorem_for_reserved_name(
                m,
                &thm_name,
                levels,
                "Lean.Meta.mkHCongrWithArityForConst?",
                464,
            )
        },
        |_, _| Ok(None),
    )
}

/// `mkCongrSimpForConst? declName levels`: the reserved `congr_simp` theorem of `declName`; a
/// failure is traced (`congr.thm`) and gives none.
pub fn mk_congr_simp_for_const_q(
    m: &mut MetaM<'_>,
    decl_name: Name,
    levels: lean_types::List<lean_types::lean::level::Level>,
) -> MetaResult<Option<CongrTheorem>> {
    let thm_name = Name::str(decl_name, lean_obj::LString::new("congr_simp"));
    lean_obj::except::try_catch(
        m,
        |m| {
            congr_theorem_for_reserved_name(
                m,
                &thm_name,
                levels,
                "Lean.Meta.mkCongrSimpForConst?",
                481,
            )
        },
        |m, ex| {
            not_generated(m, &thm_name, ex)?;
            Ok(None)
        },
    )
}

/// What `mkCongrSimpForConst?` traces of the exception `ex` that it catches.
pub(crate) fn not_generated(
    m: &mut MetaM<'_>,
    thm: &Name,
    ex: lean_types::lean::exception::Exception,
) -> MetaResult<()> {
    crate::core::rt::trace::trace(m, C_CONGR_THM.get(), || {
        let name = crate::core::rt::message::of_name(thm);
        let why = crate::env::exception::to_message_data(ex);
        m!("failed to generate `", name, "` ", why)
    })
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    #[lean_obj::lean_export("Lean.Meta.mkCongrSimp?", boxed)]
    pub fn mk_congr_simp_q(
        m: &mut MetaM<'_>,
        f: Expr,
        subsingleton_inst_implicit_rhs: bool,
        max_args: lean_types::Option<Nat>,
    ) -> MetaResult<lean_types::Option<CongrTheorem>> {
        Ok(lean_types::Option::from_option(super::mk_congr_simp_q(
            m,
            f,
            subsingleton_inst_implicit_rhs,
            max_args.get().cloned(),
        )?))
    }

    #[lean_obj::lean_export("Lean.Meta.mkHCongrWithArityForConst?", boxed)]
    pub fn mk_h_congr_with_arity_for_const_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
        levels: lean_types::List<lean_types::lean::level::Level>,
        num_args: Nat,
    ) -> MetaResult<lean_types::Option<CongrTheorem>> {
        Ok(lean_types::Option::from_option(
            super::mk_h_congr_with_arity_for_const_q(m, decl_name, levels, &num_args)?,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.mkCongrSimpForConst?", boxed)]
    pub fn mk_congr_simp_for_const_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
        levels: lean_types::List<lean_types::lean::level::Level>,
    ) -> MetaResult<lean_types::Option<CongrTheorem>> {
        Ok(lean_types::Option::from_option(
            super::mk_congr_simp_for_const_q(m, decl_name, levels)?,
        ))
    }

    #[lean_obj::lean_export("Lean.Meta.isHCongrReservedNameSuffix", boxed)]
    pub fn is_hcongr_reserved_name_suffix(s: lean_obj::LString) -> bool {
        super::is_hcongr_reserved_name_suffix(s.as_str())
    }

    /// `isCongrReservedNameSuffix s`: `isHCongrReservedNameSuffix s || s == congrSimpSuffix`.
    #[lean_obj::lean_export("Lean.Meta.isCongrReservedNameSuffix", boxed)]
    pub fn is_congr_reserved_name_suffix(s: lean_obj::LString) -> bool {
        super::is_hcongr_reserved_name_suffix(s.as_str()) || s.as_str() == "congr_simp"
    }
    use super::*;
}
