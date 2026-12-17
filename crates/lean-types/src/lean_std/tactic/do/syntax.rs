//! Lean module `Std.Tactic.Do.Syntax`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.VCGen.Config")]
#[derive(LeanConfig)]
#[lean(proj = "Lean.Elab.Tactic.Do.VCGen.Config.trivial", of = "trivial")]
#[lean(proj = "Lean.Elab.Tactic.Do.VCGen.Config.leave", of = "leave")]
#[lean(proj = "Lean.Elab.Tactic.Do.VCGen.Config.elimLets", of = "elimLets")]
#[lean(proj = "Lean.Elab.Tactic.Do.VCGen.Config.jp", of = "jp")]
#[lean(proj = "Lean.Elab.Tactic.Do.VCGen.Config.stepLimit", of = "stepLimit")]
#[lean(
    proj = "Lean.Elab.Tactic.Do.VCGen.Config.errorOnMissingSpec",
    of = "errorOnMissingSpec"
)]
#[lean(proj = "Lean.Elab.Tactic.Do.VCGen.Config.debug", of = "debug")]
#[lean(
    proj = "Lean.Elab.Tactic.Do.VCGen.Config.internalize",
    of = "internalize"
)]
#[lean(arg = trivial, ty = bool)]
#[lean(arg = leave, ty = bool)]
#[lean(arg = elim_lets, ty = bool)]
#[lean(arg = jp, ty = bool)]
#[lean(arg = step_limit, ty = crate::Option<lean_obj::Nat>)]
#[lean(arg = error_on_missing_spec, ty = bool)]
#[lean(arg = debug, ty = bool)]
#[lean(arg = internalize, ty = bool)]
#[lean(struct_ctor = "Lean.Elab.Tactic.Do.VCGen.Config.mk")]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = crate::Option::none())]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
pub struct Config {
    trivial: bool,
    leave: bool,
    elim_lets: bool,
    jp: bool,
    step_limit: crate::Option<lean_obj::Nat>,
    error_on_missing_spec: bool,
    debug: bool,
    internalize: bool,
}

#[lean_obj::lean_enum("Lean.Parser.Tactic.MCasesPat")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <MCasesPat as MCasesPatApi>::one(<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
pub enum MCasesPat {
    One { name: crate::init::prelude::TSyntax },
    Clear,
    Tuple { args: crate::List<MCasesPat> },
    Alts { args: crate::List<MCasesPat> },
    Pure { h: crate::init::prelude::TSyntax },
    Stateful { h: crate::init::prelude::TSyntax },
}

#[lean_obj::lean_enum("Lean.Parser.Tactic.MRefinePat")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <MRefinePat as MRefinePatApi>::one(<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
pub enum MRefinePat {
    One { name: crate::init::prelude::TSyntax },
    Tuple { args: crate::List<MRefinePat> },
    Pure { h: crate::init::prelude::TSyntax },
    Stateful { h: crate::init::prelude::TSyntax },
    Hole { name: crate::init::prelude::TSyntax },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Config;
    pub struct MCasesPat;
    pub struct MRefinePat;
}
