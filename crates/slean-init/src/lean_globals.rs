//! Typed readers of the globals this crate defines that the workspace reads, under their Lean
//! modules' paths: each reads the crate's own storage by its C symbol (spec 016 FR59).
//! Hand-maintained: a reader a port needs is added here.
pub mod init {
    pub mod control {
        pub mod id {
            lean_obj::global! {
                /// `Id.instMonad`
                pub static INST_MONAD: lean_types::init::prelude::Monad<lean_obj::Obj> = "l_Id_instMonad";
            }
        }
    }
    pub mod data {
        pub mod format {
            pub mod basic {
                lean_obj::global! {
                    /// `Std.instToFormatString`
                    pub static INST_TO_FORMAT_STRING: lean_types::init::data::format::basic::ToFormat<lean_obj::LString> = "l_Std_instToFormatString";
                    /// `Std.Format.defWidth`
                    pub static DEF_WIDTH: lean_obj::Nat = "l_Std_Format_defWidth";
                }
            }
            pub mod syntax {
                lean_obj::global! {
                    /// `Lean.Syntax.instToString`
                    pub static INST_TO_STRING: lean_types::init::data::to_string::basic::ToString<lean_types::init::prelude::Syntax> = "l_Lean_Syntax_instToString";
                }
            }
        }
        pub mod hashable {
            lean_obj::global! {
                /// `instHashableNat`
                pub static INST_HASHABLE_NAT: lean_types::init::prelude::Hashable<lean_obj::Nat> = "l_instHashableNat";
            }
        }
        pub mod int {
            pub mod linear {
                lean_obj::global! {
                    /// `Int.Internal.Linear.instBEqExpr`
                    pub static INST_B_EQ_EXPR: lean_types::init::prelude::BEq<lean_types::init::data::int::linear::Expr> = "l_Int_Internal_Linear_instBEqExpr";
                    /// `Int.Internal.Linear.instBEqPoly`
                    pub static INST_B_EQ_POLY: lean_types::init::prelude::BEq<lean_types::init::data::int::linear::Poly> = "l_Int_Internal_Linear_instBEqPoly";
                }
            }
        }
        pub mod random {
            lean_obj::global! {
                /// `IO.stdGenRef`
                pub static STD_GEN_REF: lean_obj::Obj = "l_IO_stdGenRef";
            }
        }
        pub mod rat {
            pub mod basic {
                lean_obj::global! {
                    /// `Rat.instNatCast`
                    pub static INST_NAT_CAST: lean_types::init::data::cast::NatCast<lean_types::init::data::rat::basic::Rat> = "l_Rat_instNatCast";
                }
            }
        }
    }
    pub mod grind {
        pub mod ac {
            lean_obj::global! {
                /// `Lean.Grind.AC.instInhabitedSeq`
                pub static INST_INHABITED_SEQ: lean_types::init::prelude::Inhabited<lean_types::init::grind::ac::Seq> = "l_Lean_Grind_AC_instInhabitedSeq";
                /// `Lean.Grind.AC.instInhabitedExpr`
                pub static INST_INHABITED_EXPR: lean_types::init::prelude::Inhabited<lean_types::init::grind::ac::Expr> = "l_Lean_Grind_AC_instInhabitedExpr";
            }
        }
        pub mod ring {
            pub mod comm_solver {
                lean_obj::global! {
                    /// `Lean.Grind.CommRing.instBEqPoly`
                    pub static INST_B_EQ_POLY: lean_types::init::prelude::BEq<lean_types::init::grind::ring::comm_solver::Poly> = "l_Lean_Grind_CommRing_instBEqPoly";
                    /// `Lean.Grind.CommRing.instInhabitedPoly.default`
                    pub static INST_INHABITED_POLY_DEFAULT: lean_types::init::grind::ring::comm_solver::Poly = "l_Lean_Grind_CommRing_instInhabitedPoly_default";
                    /// `Lean.Grind.CommRing.instBEqExpr`
                    pub static INST_B_EQ_EXPR: lean_types::init::prelude::BEq<lean_types::init::grind::ring::comm_solver::Expr> = "l_Lean_Grind_CommRing_instBEqExpr";
                    /// `Lean.Grind.CommRing.instHashableExpr`
                    pub static INST_HASHABLE_EXPR: lean_types::init::prelude::Hashable<lean_types::init::grind::ring::comm_solver::Expr> = "l_Lean_Grind_CommRing_instHashableExpr";
                    /// `Lean.Grind.CommRing.instHashablePoly`
                    pub static INST_HASHABLE_POLY: lean_types::init::prelude::Hashable<lean_types::init::grind::ring::comm_solver::Poly> = "l_Lean_Grind_CommRing_instHashablePoly";
                    /// `Lean.Grind.CommRing.instInhabitedExpr.default`
                    pub static INST_INHABITED_EXPR_DEFAULT: lean_types::init::grind::ring::comm_solver::Expr = "l_Lean_Grind_CommRing_instInhabitedExpr_default";
                    /// `Lean.Grind.CommRing.instHashableMon`
                    pub static INST_HASHABLE_MON: lean_types::init::prelude::Hashable<lean_types::init::grind::ring::comm_solver::Mon> = "l_Lean_Grind_CommRing_instHashableMon";
                    /// `Lean.Grind.CommRing.instBEqMon`
                    pub static INST_B_EQ_MON: lean_types::init::prelude::BEq<lean_types::init::grind::ring::comm_solver::Mon> = "l_Lean_Grind_CommRing_instBEqMon";
                }
            }
        }
    }
    pub mod meta {
        pub mod defs {
            lean_obj::global! {
                /// `Lean.githash`
                pub static GITHASH: lean_obj::LString = "l_Lean_githash";
                /// `Lean.Name.instRepr`
                pub static NAME_INST_REPR: lean_types::init::data::repr::Repr<lean_types::init::prelude::Name> = "l_Lean_Name_instRepr";
                /// `Lean.versionString`
                pub static VERSION_STRING: lean_obj::LString = "l_Lean_versionString";
                /// `Lean.instQuoteNameMkStr1`
                pub static INST_QUOTE_NAME_MK_STR1: lean_types::init::meta::defs::Quote<lean_types::init::prelude::Name> = "l_Lean_instQuoteNameMkStr1";
            }
        }
    }
    pub mod meta_types {
        lean_obj::global! {
            /// `Lean.Meta.Simp.instInhabitedConfig.default`
            pub static INST_INHABITED_CONFIG_DEFAULT: lean_types::init::meta_types::SimpConfig = "l_Lean_Meta_Simp_instInhabitedConfig_default";
            /// `Lean.Meta.Simp.neutralConfig`
            pub static NEUTRAL_CONFIG: lean_types::init::meta_types::SimpConfig = "l_Lean_Meta_Simp_neutralConfig";
            /// `Lean.instInhabitedNameGenerator.default`
            pub static INST_INHABITED_NAME_GENERATOR_DEFAULT: lean_types::init::meta_types::NameGenerator = "l_Lean_instInhabitedNameGenerator_default";
        }
    }
    pub mod omega {
        pub mod constraint {
            lean_obj::global! {
                /// `Lean.Omega.Constraint.instToString`
                pub static INST_TO_STRING: lean_types::init::data::to_string::basic::ToString<lean_types::init::omega::constraint::Constraint> = "l_Lean_Omega_Constraint_instToString";
            }
        }
        pub mod linear_combo {
            lean_obj::global! {
                /// `Lean.Omega.LinearCombo.instToString`
                pub static INST_TO_STRING: lean_types::init::data::to_string::basic::ToString<lean_types::init::omega::linear_combo::LinearCombo> = "l_Lean_Omega_LinearCombo_instToString";
            }
        }
    }
    pub mod prelude {
        lean_obj::global! {
            /// `Lean.maxRecDepthErrorMessage`
            pub static MAX_REC_DEPTH_ERROR_MESSAGE: lean_obj::LString = "l_Lean_maxRecDepthErrorMessage";
            /// `Lean.identKind`
            pub static IDENT_KIND: lean_types::init::prelude::Name = "l_Lean_identKind";
            /// `Lean.nameLitKind`
            pub static NAME_LIT_KIND: lean_types::init::prelude::Name = "l_Lean_nameLitKind";
            /// `Lean.scientificLitKind`
            pub static SCIENTIFIC_LIT_KIND: lean_types::init::prelude::Name = "l_Lean_scientificLitKind";
            /// `Lean.strLitKind`
            pub static STR_LIT_KIND: lean_types::init::prelude::Name = "l_Lean_strLitKind";
            /// `ByteArray.empty`
            pub static BYTE_ARRAY_EMPTY: lean_types::ByteArray = "l_ByteArray_empty";
            /// `instHashableString`
            pub static INST_HASHABLE_STRING: lean_types::init::prelude::Hashable<lean_obj::LString> = "l_instHashableString";
            /// `Lean.charLitKind`
            pub static CHAR_LIT_KIND: lean_types::init::prelude::Name = "l_Lean_charLitKind";
            /// `System.Platform.numBits`
            pub static NUM_BITS: lean_obj::Nat = "l_System_Platform_numBits";
            /// `Lean.interpolatedStrLitKind`
            pub static INTERPOLATED_STR_LIT_KIND: lean_types::init::prelude::Name = "l_Lean_interpolatedStrLitKind";
            /// `Lean.numLitKind`
            pub static NUM_LIT_KIND: lean_types::init::prelude::Name = "l_Lean_numLitKind";
            /// `Lean.Macro.instInhabitedMethods.default`
            pub static INST_INHABITED_METHODS_DEFAULT: lean_types::init::prelude::Methods = "l_Lean_Macro_instInhabitedMethods_default";
            /// `Lean.choiceKind`
            pub static CHOICE_KIND: lean_types::init::prelude::Name = "l_Lean_choiceKind";
            /// `Lean.hexnumKind`
            pub static HEXNUM_KIND: lean_types::init::prelude::Name = "l_Lean_hexnumKind";
            /// `Lean.nullKind`
            pub static NULL_KIND: lean_types::init::prelude::Name = "l_Lean_nullKind";
            /// `Lean.interpolatedStrKind`
            pub static INTERPOLATED_STR_KIND: lean_types::init::prelude::Name = "l_Lean_interpolatedStrKind";
            /// `Lean.firstFrontendMacroScope`
            pub static FIRST_FRONTEND_MACRO_SCOPE: lean_obj::Nat = "l_Lean_firstFrontendMacroScope";
            /// `Lean.instInhabitedName`
            pub static INST_INHABITED_NAME: lean_types::init::prelude::Inhabited<lean_types::init::prelude::Name> = "l_Lean_instInhabitedName";
            /// `Lean.fieldIdxKind`
            pub static FIELD_IDX_KIND: lean_types::init::prelude::Name = "l_Lean_fieldIdxKind";
            /// `Lean.instInhabitedSyntax`
            pub static INST_INHABITED_SYNTAX: lean_types::init::prelude::Inhabited<lean_types::init::prelude::Syntax> = "l_Lean_instInhabitedSyntax";
            /// `Lean.Name.instBEq`
            pub static INST_B_EQ: lean_types::init::prelude::BEq<lean_types::init::prelude::Name> = "l_Lean_Name_instBEq";
            /// `Lean.hygieneInfoKind`
            pub static HYGIENE_INFO_KIND: lean_types::init::prelude::Name = "l_Lean_hygieneInfoKind";
            /// `Lean.groupKind`
            pub static GROUP_KIND: lean_types::init::prelude::Name = "l_Lean_groupKind";
            /// `Lean.instHashableName`
            pub static INST_HASHABLE_NAME: lean_types::init::prelude::Hashable<lean_types::init::prelude::Name> = "l_Lean_instHashableName";
        }
    }
    pub mod system {
        pub mod file_path {
            lean_obj::global! {
                /// `System.FilePath.exeExtension`
                pub static EXE_EXTENSION: lean_obj::LString = "l_System_FilePath_exeExtension";
            }
        }
        pub mod io {
            lean_obj::global! {
                /// `instMonadBaseIO`
                pub static INST_MONAD_BASE_IO: lean_types::init::prelude::Monad<lean_obj::Obj> = "l_instMonadBaseIO";
            }
        }
        pub mod io_error {
            lean_obj::global! {
                /// `instInhabitedError`
                pub static INST_INHABITED_ERROR: lean_types::init::prelude::Inhabited<lean_types::init::system::io_error::Error> = "l_instInhabitedError";
            }
        }
        pub mod platform {
            lean_obj::global! {
                /// `System.Platform.target`
                pub static TARGET: lean_obj::LString = "l_System_Platform_target";
            }
        }
    }
}
