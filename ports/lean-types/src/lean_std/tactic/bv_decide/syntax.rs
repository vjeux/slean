//! Lean module `Std.Tactic.BVDecide.Syntax`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Tactic.BVDecide.BVDecideConfig")]
#[derive(LeanConfig)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.timeout",
    of = "timeout"
)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.trimProofs",
    of = "trimProofs"
)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.binaryProofs",
    of = "binaryProofs"
)]
#[lean(proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.acNf", of = "acNf")]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.andFlattening",
    of = "andFlattening"
)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.embeddedConstraintSubst",
    of = "embeddedConstraintSubst"
)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.structures",
    of = "structures"
)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.fixedInt",
    of = "fixedInt"
)]
#[lean(proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.enums", of = "enums")]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.graphviz",
    of = "graphviz"
)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.maxSteps",
    of = "maxSteps"
)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.shortCircuit",
    of = "shortCircuit"
)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.solverMode",
    of = "solverMode"
)]
#[lean(proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.uf", of = "uf")]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.cegarRounds",
    of = "cegarRounds"
)]
#[lean(proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.epr", of = "epr")]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.eprSymBreak",
    of = "eprSymBreak"
)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.eprProjections",
    of = "eprProjections"
)]
#[lean(
    proj = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.eprRepairStratification",
    of = "eprRepairStratification"
)]
#[lean(arg = timeout, ty = lean_obj::Nat)]
#[lean(arg = trim_proofs, ty = bool)]
#[lean(arg = binary_proofs, ty = bool)]
#[lean(arg = ac_nf, ty = bool)]
#[lean(arg = and_flattening, ty = bool)]
#[lean(arg = embedded_constraint_subst, ty = bool)]
#[lean(arg = structures, ty = bool)]
#[lean(arg = fixed_int, ty = bool)]
#[lean(arg = enums, ty = bool)]
#[lean(arg = graphviz, ty = bool)]
#[lean(arg = max_steps, ty = lean_obj::Nat)]
#[lean(arg = short_circuit, ty = bool)]
#[lean(arg = solver_mode, ty = SolverMode)]
#[lean(arg = uf, ty = bool)]
#[lean(arg = cegar_rounds, ty = lean_obj::Nat)]
#[lean(arg = epr, ty = bool)]
#[lean(arg = epr_sym_break, ty = EprSymBreak)]
#[lean(arg = epr_projections, ty = bool)]
#[lean(arg = epr_repair_stratification, ty = bool)]
#[lean(struct_ctor = "Lean.Elab.Tactic.BVDecide.BVDecideConfig.mk")]
#[lean(dflt_arg = lean_obj::Nat::from_u64 (10))]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = lean_obj::Nat::from_u64 (100000))]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = SolverMode::Proof)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = lean_obj::Nat::from_u64 (1000))]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = EprSymBreak::Simple)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
pub struct BVDecideConfig {
    timeout: lean_obj::Nat,
    trim_proofs: bool,
    binary_proofs: bool,
    ac_nf: bool,
    and_flattening: bool,
    embedded_constraint_subst: bool,
    structures: bool,
    fixed_int: bool,
    enums: bool,
    graphviz: bool,
    max_steps: lean_obj::Nat,
    short_circuit: bool,
    #[lean(scalar = u8)]
    solver_mode: SolverMode,
    uf: bool,
    cegar_rounds: lean_obj::Nat,
    epr: bool,
    #[lean(scalar = u8)]
    epr_sym_break: EprSymBreak,
    epr_projections: bool,
    epr_repair_stratification: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.BVDecide.EprConfig", trivial)]
#[derive(LeanConfig)]
#[lean(arg = to_bv_decide_config, ty = BVDecideConfig)]
#[lean(struct_ctor = "Lean.Elab.Tactic.BVDecide.EprConfig.mk")]
pub struct EprConfig {
    #[lean("toBVDecideConfig")]
    to_bv_decide_config: BVDecideConfig,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.BVDecide.EprSymBreak")]
#[derive(LeanConfig)]
#[lean(skip(Elim))]
pub enum EprSymBreak {
    Off,
    Simple,
    Full,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.BVDecide.SolverMode")]
#[derive(LeanConfig)]
#[lean(skip(Elim))]
pub enum SolverMode {
    Proof,
    Counterexample,
    Default,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BVDecideConfig;
    pub struct EprConfig;
}
