//! Unit tests of `slean_lean::compiler_ir::compiler::init_attr`, moved from `src/compiler_ir/compiler/init_attr.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, Name, NameView};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::{ParametricAttribute, ParametricAttributeApi};
use lean_types::lean::environment::{LeanEnvironment, PersistentEnvExtension};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::setup::IRPhases;
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};
use slean_lean::compiler_ir::compiler::init_attr::*;

mod foreign_inits_tests {
    /// spec 011 FR32: an import whose modules lack one whose initializers ran in the process is
    /// told which; the toolchain's own modules are never among them.
    #[test]
    fn an_import_lacking_an_initialized_module_is_told_which() {
        super::note_initialized("Mathlib.Tactic.SetLike".to_string());
        super::note_initialized("Lean.Elab.Tactic.Omega".to_string());
        assert_eq!(
            super::foreign_inits(&|m| m != "Mathlib.Tactic.SetLike"),
            Some("Mathlib.Tactic.SetLike".to_string())
        );
        assert_eq!(
            super::foreign_inits(&|m| m != "Lean.Elab.Tactic.Omega"),
            None
        );
        assert_eq!(super::foreign_inits(&|_| true), None);
    }
}
