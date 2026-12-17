//! Lean module `Lake.Build.Key`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lake.BuildKey")]
#[derive(LeanHashable, LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(default = <BuildKey as BuildKeyApi>::module(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub enum BuildKey {
    Module {
        module: crate::init::prelude::Name,
    },
    Package {
        package: crate::init::prelude::Name,
    },
    PackageModule {
        package: crate::init::prelude::Name,
        module: crate::init::prelude::Name,
    },
    PackageTarget {
        package: crate::init::prelude::Name,
        target: crate::init::prelude::Name,
    },
    Facet {
        target: BuildKey,
        facet: crate::init::prelude::Name,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BuildKey;
}
