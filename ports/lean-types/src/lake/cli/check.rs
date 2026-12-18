//! Lean module `Lake.CLI.Check`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lake.Check.CheckReport")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(skip(ToJson), skip(FromJson))]
pub struct CheckReport {
    #[lean("resolve_dependencies")]
    resolve_dependencies: StepReport,
    #[lean("build_report")]
    build_report: StepReport,
    #[lean("check_axioms")]
    check_axioms: StepReport,
    #[lean("kernel_reports")]
    kernel_reports: crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, StepReport>,
}

#[lean_obj::lean_struct("Lake.Check.CompareReport")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(skip(ToJson), skip(FromJson))]
pub struct CompareReport {
    #[lean("resolve_dependencies")]
    resolve_dependencies: StepReport,
    #[lean("build_challenge")]
    build_challenge: StepReport,
    #[lean("export_challenge")]
    export_challenge: StepReport,
    #[lean("build_solution")]
    build_solution: StepReport,
    #[lean("export_solution")]
    export_solution: StepReport,
    #[lean("compare_statements")]
    compare_statements: StepReport,
    #[lean("check_axioms")]
    check_axioms: StepReport,
    #[lean("kernel_reports")]
    kernel_reports: crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, StepReport>,
    config: Config,
}

#[lean_obj::lean_struct("Lake.Check.Config")]
#[derive(LeanToJson, LeanFromJson, LeanRepr)]
pub struct Config {
    #[lean("challenge_module")]
    challenge_module: lean_obj::LString,
    #[lean("solution_module")]
    solution_module: lean_obj::LString,
    #[lean("theorem_names")]
    theorem_names: lean_obj::LArray<lean_obj::LString>,
    #[lean("definition_names")]
    definition_names: crate::Option<lean_obj::LArray<lean_obj::LString>>,
    #[lean("permitted_axioms")]
    permitted_axioms: lean_obj::LArray<lean_obj::LString>,
    #[lean("enable_nanoda?")]
    enable_nanoda_q: crate::Option<crate::Boxed<bool>>,
    #[lean("external_kernels?")]
    external_kernels_q: crate::Option<
        crate::lean_std::data::tree_map::basic::TreeMap<
            lean_obj::LString,
            lean_obj::LArray<lean_obj::LString>,
        >,
    >,
}

#[lean_obj::lean_enum("Lake.Check.Judgement")]
#[derive(LeanToJson, LeanFromJson, LeanRepr)]
#[lean(skip(Repr), skip(ToJson), skip(FromJson), skip(Elim))]
pub enum Judgement {
    Accepted,
    Failure,
}

#[lean_obj::lean_enum("Lake.Check.Output")]
#[derive(LeanToJson, LeanFromJson, LeanRepr, LeanDecidableEq)]
#[lean(
    skip(Repr),
    skip(ToJson),
    skip(FromJson),
    skip(DecidableEq),
    skip(Elim)
)]
pub enum Output {
    Str {
        string: lean_obj::LString,
    },
    Proc {
        stdout: lean_obj::LString,
        stderr: lean_obj::LString,
    },
}

#[lean_obj::lean_struct("Lake.Check.Report")]
#[derive(LeanToJson)]
#[lean(skip(ToJson))]
pub struct Report<T0> {
    version: crate::lake::util::version::StdVer,
    #[lean(scalar = u8)]
    judgement: Judgement,
    report: T0,
    sandboxed: bool,
}

#[lean_obj::lean_enum("Lake.Check.StepJudgement")]
#[derive(LeanToJson, LeanFromJson, LeanRepr)]
#[lean(skip(Repr), skip(ToJson), skip(FromJson), skip(Elim))]
pub enum StepJudgement {
    Success,
    Failure,
    Skipped,
}

#[lean_obj::lean_struct("Lake.Check.StepReport")]
#[derive(LeanToJson, LeanFromJson, LeanRepr)]
#[lean(skip(Repr), skip(ToJson), skip(FromJson))]
pub struct StepReport {
    #[lean(scalar = u8)]
    judgement: StepJudgement,
    output: Output,
}

#[lean_obj::lean_enum("_private.Lake.CLI.Check.0.Lake.Check.ModuleKind")]
#[derive(LeanHashable, LeanRepr)]
pub enum ModuleKind {
    Check,
    Solution,
    Challenge,
}

#[lean_obj::lean_enum("_private.Lake.CLI.Check.0.Lake.Check.Step")]
#[derive(LeanHashable)]
#[lean(skip(Hashable), skip(Elim))]
pub enum Step {
    ResolveDependencies,
    BuildModule {
        #[lean(scalar = u8)]
        kind: ModuleKind,
    },
    ExportModule {
        #[lean(scalar = u8)]
        kind: ModuleKind,
    },
    CompareStatements,
    CheckAxioms,
    Kernel {
        name: lean_obj::LString,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CheckReport;
    pub struct CompareReport;
    pub struct Config;
    pub struct Output;
    pub struct Report<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct StepReport;
    pub struct Step;
}
