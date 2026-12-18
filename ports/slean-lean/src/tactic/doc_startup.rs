//! Startup code: the docstrings of slean-tactic's documented `builtin_initialize` attribute
//! registrations (`/-- … -/ builtin_initialize registerBuiltinAttribute …`), each an initFn's
//! `_regBuiltin…docString_1` step (spec 002 FR24): `addBuiltinDocString` on the attribute's
//! declaration (the initFn's own hygienic name), with the text the reference's `findDocString?`
//! returns.

use lean_types::init::system::io_error::Error as IoError;

fn add(module: &[&str], decl: &[&str], ctx: u64, doc: &str) -> Result<(), IoError> {
    crate::parser::safe::doc_extension::rest::add_builtin_doc_string(
        crate::core::rt::names::hygienic_private_name(module, decl, ctx, 2),
        lean_obj::LString::new(&format!("{doc}\n")),
    )
}

/// The docstring of src/Lean/Meta/Tactic/ElimInfo.lean: `cases_eliminator`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.ElimInfo.0.Lean.Meta.initFn._regBuiltin._private.Lean.Meta.Tactic.ElimInfo.0.Lean.Meta.initFn.docString_1._@.Lean.Meta.Tactic.ElimInfo.913872705._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_string_cases_eliminator() -> Result<(), IoError> {
    add(
        &["Lean", "Meta", "Tactic", "ElimInfo"],
        &["Lean", "Meta", "initFn"],
        913872705,
        "Registers a custom eliminator for the `cases` tactic.\n\nWhenever the types of the targets in an `cases` call matches a custom eliminator, it is used\ninstead of the `casesOn` eliminator. This can be useful for redefining the default eliminator to a\nmore useful one.\n\nExample:\n```lean example\nstructure Three where\n  val : Fin 3\n\nexample (x : Three) (p : Three → Prop) : p x := by\n  cases x\n  -- val : Fin 3 ⊢ p ⟨val⟩\n\n@[cases_eliminator, elab_as_elim]\ndef Three.myRec {motive : Three → Sort u}\n    (zero : motive ⟨0⟩) (one : motive ⟨1⟩) (two : motive ⟨2⟩) :\n    ∀ x, motive x\n  | ⟨0⟩ => zero | ⟨1⟩ => one | ⟨2⟩ => two\n\nexample (x : Three) (p : Three → Prop) : p x := by\n  cases x\n  -- ⊢ p ⟨0⟩\n  -- ⊢ p ⟨1⟩\n  -- ⊢ p ⟨2⟩\n```\n\n`@[induction_eliminator]` works similarly for the `induction` tactic.",
    )
}

/// The docstring of src/Lean/Meta/Tactic/ElimInfo.lean: `induction_eliminator`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.ElimInfo.0.Lean.Meta.initFn._regBuiltin._private.Lean.Meta.Tactic.ElimInfo.0.Lean.Meta.initFn.docString_1._@.Lean.Meta.Tactic.ElimInfo.2729305610._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_string_induction_eliminator() -> Result<(), IoError> {
    add(
        &["Lean", "Meta", "Tactic", "ElimInfo"],
        &["Lean", "Meta", "initFn"],
        2729305610,
        "Registers a custom eliminator for the `induction` tactic.\n\nWhenever the types of the targets in an `induction` call matches a custom eliminator, it is used\ninstead of the recursor. This can be useful for redefining the default eliminator to a more useful\none.\n\nExample:\n```lean example\nstructure Three where\n  val : Fin 3\n\nexample (x : Three) (p : Three → Prop) : p x := by\n  induction x\n  -- val : Fin 3 ⊢ p ⟨val⟩\n\n@[induction_eliminator, elab_as_elim]\ndef Three.myRec {motive : Three → Sort u}\n    (zero : motive ⟨0⟩) (one : motive ⟨1⟩) (two : motive ⟨2⟩) :\n    ∀ x, motive x\n  | ⟨0⟩ => zero | ⟨1⟩ => one | ⟨2⟩ => two\n\nexample (x : Three) (p : Three → Prop) : p x := by\n  induction x\n  -- ⊢ p ⟨0⟩\n  -- ⊢ p ⟨1⟩\n  -- ⊢ p ⟨2⟩\n```\n\n`@[cases_eliminator]` works similarly for the `cases` tactic.",
    )
}

/// The docstring of src/Lean/Meta/Tactic/Rfl.lean: `refl`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Rfl.0.Lean.Meta.Rfl.initFn._regBuiltin._private.Lean.Meta.Tactic.Rfl.0.Lean.Meta.Rfl.initFn.docString_1._@.Lean.Meta.Tactic.Rfl.914023288._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_string_refl() -> Result<(), IoError> {
    add(
        &["Lean", "Meta", "Tactic", "Rfl"],
        &["Lean", "Meta", "Rfl", "initFn"],
        914023288,
        "Tags reflexivity lemmas to be used by the `rfl` tactic.\n\nA reflexivity lemma should have the conclusion `r x x` where `r` is an arbitrary relation.\n\nIt is not possible to tag reflexivity lemmas for `=` using this attribute. These are handled as a\nspecial case in the `rfl` tactic.",
    )
}

/// The docstring of src/Lean/Meta/Tactic/Symm.lean: `symm`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Symm.0.Lean.Meta.Symm.initFn._regBuiltin._private.Lean.Meta.Tactic.Symm.0.Lean.Meta.Symm.initFn.docString_1._@.Lean.Meta.Tactic.Symm.3447505512._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_string_symm() -> Result<(), IoError> {
    add(
        &["Lean", "Meta", "Tactic", "Symm"],
        &["Lean", "Meta", "Symm", "initFn"],
        3447505512,
        "Tags symmetry lemmas to be used by the `symm` tactic.\n\nA symmetry lemma should be of the form `r x y → r y x` where `r` is an arbitrary relation.",
    )
}

/// The docstring of src/Lean/Elab/Tactic/Monotonicity.lean: `partial_fixpoint_monotone`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Monotonicity.0.Lean.Meta.Monotonicity.initFn._regBuiltin._private.Lean.Elab.Tactic.Monotonicity.0.Lean.Meta.Monotonicity.initFn.docString_1._@.Lean.Elab.Tactic.Monotonicity.1250514167._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_string_partial_fixpoint_monotone() -> Result<(), IoError> {
    add(
        &["Lean", "Elab", "Tactic", "Monotonicity"],
        &["Lean", "Meta", "Monotonicity", "initFn"],
        1250514167,
        "Registers a monotonicity theorem for `partial_fixpoint`.\n\nMonotonicity theorems should have `Lean.Order.monotone ...` as a conclusion. They are used in the\n`monotonicity` tactic (scoped in the `Lean.Order` namespace) to automatically prove monotonicity\nfor functions defined using `partial_fixpoint`.",
    )
}
