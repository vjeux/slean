//! Lean module `Init.Tactics`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Parser.Tactic.DecideConfig")]
#[derive(LeanConfig)]
#[lean(proj = "Lean.Parser.Tactic.DecideConfig.kernel", of = "kernel")]
#[lean(proj = "Lean.Parser.Tactic.DecideConfig.native", of = "native")]
#[lean(proj = "Lean.Parser.Tactic.DecideConfig.zetaReduce", of = "zetaReduce")]
#[lean(proj = "Lean.Parser.Tactic.DecideConfig.revert", of = "revert")]
#[lean(arg = kernel, ty = bool)]
#[lean(arg = native, ty = bool)]
#[lean(arg = zeta_reduce, ty = bool)]
#[lean(arg = revert, ty = bool)]
#[lean(struct_ctor = "Lean.Parser.Tactic.DecideConfig.mk")]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
pub struct DecideConfig {
    kernel: bool,
    native: bool,
    zeta_reduce: bool,
    revert: bool,
}

#[lean_obj::lean_struct("Lean.Parser.Tactic.LibrarySearchConfig")]
#[derive(LeanConfig)]
#[lean(proj = "Lean.Parser.Tactic.LibrarySearchConfig.grind", of = "grind")]
#[lean(proj = "Lean.Parser.Tactic.LibrarySearchConfig.try?", of = "try?")]
#[lean(proj = "Lean.Parser.Tactic.LibrarySearchConfig.star", of = "star")]
#[lean(proj = "Lean.Parser.Tactic.LibrarySearchConfig.all", of = "all")]
#[lean(arg = grind, ty = bool)]
#[lean(arg = try_q, ty = bool)]
#[lean(arg = star, ty = bool)]
#[lean(arg = all, ty = bool)]
#[lean(struct_ctor = "Lean.Parser.Tactic.LibrarySearchConfig.mk")]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
pub struct LibrarySearchConfig {
    grind: bool,
    #[lean("try?")]
    try_q: bool,
    star: bool,
    all: bool,
}

/// `Lean.Parser.Tactic.ConstructorConfig` as a configuration (spec 002 FR20): its object is its boxed `first`, which
/// [`ConstructorConfig`] (a `bool`) cannot carry a descriptor for.
pub type ConstructorConfigCfg = lean_obj::Lean<kinds::ConstructorConfigCfg>;

impl lean_obj::Kind for kinds::ConstructorConfigCfg {
    type View<'a> = bool;
    fn view(o: &lean_obj::Obj) -> bool {
        o.unbox() == Some(1)
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        o.unbox().is_some()
    }
}

impl crate::derive_config::LeanConfig for ConstructorConfigCfg {
    fn config_desc() -> &'static crate::derive_config::ConfigDesc {
        static DESC: crate::derive_config::ConfigDesc = crate::derive_config::ConfigDesc {
            name: slean_base::name!("Lean.Parser.Tactic.ConstructorConfig"),
            fields: &[crate::derive_config::ConfigField {
                name: "first",
                proj: slean_base::name!("Lean.Parser.Tactic.ConstructorConfig.first"),
                ty: crate::derive_config::ConfigTy::Bool,
                get: |o: &lean_obj::Obj| o.clone(),
                set: |_: lean_obj::Obj, v: lean_obj::Obj| v,
            }],
        };
        &DESC
    }
}

impl crate::derive_config::LeanConfigTy for ConstructorConfigCfg {
    const TY: crate::derive_config::ConfigTy = crate::derive_config::ConfigTy::Ind({
        fn ind() -> &'static crate::derive_config::ConfigInd {
            static IND: crate::derive_config::ConfigInd = crate::derive_config::ConfigInd {
                name: slean_base::name!("Lean.Parser.Tactic.ConstructorConfig"),
                ctors: &[crate::derive_config::ConfigCtor {
                    name: slean_base::name!("Lean.Parser.Tactic.ConstructorConfig.mk"),
                    fields: &[crate::derive_config::ConfigTy::Bool],
                    mk: |vs: Vec<lean_obj::Obj>| -> lean_obj::Obj {
                        vs.into_iter().next().expect("one field")
                    },
                }],
                structure: Some(
                    <ConstructorConfigCfg as crate::derive_config::LeanConfig>::config_desc,
                ),
            };
            &IND
        }
        ind
    });
}

/// `Lean.Parser.Tactic.ImpossibleConfig` as a configuration (spec 002 FR20): its object is its boxed `levels`, which
/// [`ImpossibleConfig`] (a `bool`) cannot carry a descriptor for.
pub type ImpossibleConfigCfg = lean_obj::Lean<kinds::ImpossibleConfigCfg>;

impl lean_obj::Kind for kinds::ImpossibleConfigCfg {
    type View<'a> = bool;
    fn view(o: &lean_obj::Obj) -> bool {
        o.unbox() == Some(1)
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        o.unbox().is_some()
    }
}

impl crate::derive_config::LeanConfig for ImpossibleConfigCfg {
    fn config_desc() -> &'static crate::derive_config::ConfigDesc {
        static DESC: crate::derive_config::ConfigDesc = crate::derive_config::ConfigDesc {
            name: slean_base::name!("Lean.Parser.Tactic.ImpossibleConfig"),
            fields: &[crate::derive_config::ConfigField {
                name: "levels",
                proj: slean_base::name!("Lean.Parser.Tactic.ImpossibleConfig.levels"),
                ty: crate::derive_config::ConfigTy::Bool,
                get: |o: &lean_obj::Obj| o.clone(),
                set: |_: lean_obj::Obj, v: lean_obj::Obj| v,
            }],
        };
        &DESC
    }
}

impl crate::derive_config::LeanConfigTy for ImpossibleConfigCfg {
    const TY: crate::derive_config::ConfigTy = crate::derive_config::ConfigTy::Ind({
        fn ind() -> &'static crate::derive_config::ConfigInd {
            static IND: crate::derive_config::ConfigInd = crate::derive_config::ConfigInd {
                name: slean_base::name!("Lean.Parser.Tactic.ImpossibleConfig"),
                ctors: &[crate::derive_config::ConfigCtor {
                    name: slean_base::name!("Lean.Parser.Tactic.ImpossibleConfig.mk"),
                    fields: &[crate::derive_config::ConfigTy::Bool],
                    mk: |vs: Vec<lean_obj::Obj>| -> lean_obj::Obj {
                        vs.into_iter().next().expect("one field")
                    },
                }],
                structure: Some(
                    <ImpossibleConfigCfg as crate::derive_config::LeanConfig>::config_desc,
                ),
            };
            &IND
        }
        ind
    });
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DecideConfig;
    pub struct LibrarySearchConfig;
    /// `Lean.Parser.Tactic.ConstructorConfig` as a configuration.
    pub struct ConstructorConfigCfg;
    /// `Lean.Parser.Tactic.ImpossibleConfig` as a configuration.
    pub struct ImpossibleConfigCfg;
}
