//! spec 015 FR98: the environment extensions of Lean's that say what a module's code is, which are read in the module's file
//! by whoever makes a program or a library of it. Who writes a module sees to it that they're Lean's own
//! (`slean_lean::env::module_data`), and who reads one looks for them by their whole names (`slean_ir::load`): a module may
//! register an extension under any other name, one that ends as Lean's does too, and put it before Lean's.

use crate::names::NameLit;

macro_rules! code_exts {
    ($($(#[$doc:meta])* $ext:ident = $name:literal,)*) => {
        /// One of them. (Their names are the same from Lean v4.33.1 to v4.37.0.)
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum CodeExt {
            $($(#[$doc])* $ext,)*
        }

        impl CodeExt {
            pub const ALL: &[CodeExt] = &[$(CodeExt::$ext,)*];

            /// Its whole name: of one that Lean keeps private, with its module.
            pub const fn name(self) -> NameLit {
                match self {
                    $(CodeExt::$ext => crate::name!($name),)*
                }
            }
        }
    };
}

code_exts! {
    /// The functions, as `Lean.IR.Decl`s.
    Functions = "Lean.IR.declMapExt",
    /// `[init]`.
    Init = "Lean.regularInitAttr",
    /// `[builtin_init]`.
    BuiltinInit = "Lean.builtinInitAttr",
    /// `[export]`.
    Export = "Lean.exportAttr",
    /// `[implemented_by]`.
    ImplementedBy = "Lean.Compiler.implementedByAttr",
    /// The theorems of `[csimp]`.
    CSimp = "Lean.Compiler.CSimp.ext",
    /// The package, which the symbols begin with.
    Package = "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
    /// What's marked `meta`.
    Meta = "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
    /// The bodies that other modules inline and specialize, in the compiler's first phase.
    Base = "Lean.Compiler.LCNF.baseExt",
    /// The same in its second phase.
    Mono = "Lean.Compiler.LCNF.monoExt",
    /// What `leanir` compiles after the module.
    Later = "Lean.Compiler.LCNF.postponedCompileDeclsExt",
    /// Where the source declares each.
    Ranges = "Lean.declRangeExt",
}
