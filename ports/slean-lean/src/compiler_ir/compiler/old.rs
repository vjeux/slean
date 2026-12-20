//! Port of `Lean.Compiler.Old` (`src/Lean/Compiler/Old.lean`): helpers for the auxiliary names of
//! the (old) compiler passes.

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Except, ExceptApi, Name, NameApi, NameView};
use lean_types::lean::declaration::{
    AxiomValApi, ConstantValApi, Declaration, DeclarationView, DefinitionValApi, OpaqueValApi,
};
use lean_types::lean::environment::{AsyncConstantInfoApi, ConstantKind, LeanEnvironment};
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

/// `Lean.Compiler.mkEagerLambdaLiftingName`: `n._elambda_<idx>`.
#[lean_obj::lean_export("Lean.Compiler.mkEagerLambdaLiftingName", boxed)]
pub fn mk_eager_lambda_lifting_name(n: Name, idx: &Nat) -> Name {
    let idx = idx.clone();
    Name::str(n, LString::new(&format!("_elambda_{idx}")))
}

/// `Lean.Compiler.isEagerLambdaLiftingName`.
#[lean_obj::lean_export("Lean.Compiler.isEagerLambdaLiftingName", boxed)]
pub fn is_eager_lambda_lifting_name(n: &Name) -> bool {
    let mut n = n;
    loop {
        match n.view() {
            NameView::Str { pre, str } => {
                if str.as_str().starts_with("_elambda") {
                    return true;
                }
                n = pre;
            }
            NameView::Num { pre, .. } => n = pre,
            _ => return false,
        }
    }
}

/// `Lean.Compiler.getDeclNamesForCodeGen`: the definitions a declaration adds that get code.
#[lean_obj::lean_export("Lean.Compiler.getDeclNamesForCodeGen")]
pub fn get_decl_names_for_code_gen(d: Declaration) -> LArray<Name> {
    match d.view() {
        DeclarationView::DefnDecl { val } => {
            LArray::from_vec(vec![val.to_constant_val().name().clone()])
        }
        DeclarationView::OpaqueDecl { val } => {
            LArray::from_vec(vec![val.to_constant_val().name().clone()])
        }
        DeclarationView::AxiomDecl { val } => {
            LArray::from_vec(vec![val.to_constant_val().name().clone()])
        }
        DeclarationView::MutualDefnDecl { defns } => LArray::from_vec(
            defns
                .iter()
                .map(|v| v.to_constant_val().name().clone())
                .collect(),
        ),
        _ => LArray::new(),
    }
}

/// `Lean.Compiler.checkIsDefinition`.
#[lean_obj::lean_export("Lean.Compiler.checkIsDefinition")]
pub fn check_is_definition(env: LeanEnvironment, n: Name) -> Except<LString, lean_obj::Obj> {
    let info = crate::env::environment::find_async_q(env, n.clone(), false);
    let Some(info) = info.get() else {
        return Except::error(LString::new(&format!(
            "Unknown declaration `{}`",
            name_to_string(&n)
        )));
    };
    if !matches!(info.kind(), ConstantKind::Defn | ConstantKind::Opaque) {
        return Except::error(LString::new(&format!(
            "Declaration `{}` is not a definition",
            name_to_string(&n)
        )));
    }
    Except::ok(lean_obj::Obj::boxed(0))
}

/// `toString n` for a name (`Name.toString n (escape := true)`).
pub fn name_to_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `Lean.Compiler.mkUnsafeRecName`: `declName._unsafe_rec`.
#[lean_obj::lean_export("Lean.Compiler.mkUnsafeRecName")]
pub fn mk_unsafe_rec_name(decl_name: Name) -> Name {
    Name::str(decl_name, LString::new("_unsafe_rec"))
}

/// `Lean.Compiler.isUnsafeRecName?`.
#[lean_obj::lean_export("Lean.Compiler.isUnsafeRecName?", boxed)]
pub fn is_unsafe_rec_name_q(n: &Name) -> LOption<Name> {
    match n.view() {
        NameView::Str { pre, str } if str.as_str() == "_unsafe_rec" => LOption::some(pre.clone()),
        _ => LOption::none(),
    }
}
