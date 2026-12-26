//! What an import takes of a module that it comes to: the flags of `importModulesCore.go` (Lean/Environment.lean), which follow from what
//! it takes of the importing module and from how that imports it. The import goes by them, and so does the walk that builds a pack's
//! modules ahead of it (spec 017 FR58): what one takes, the other builds, and nothing else.

use lean_types::lean::environment::OLeanLevel;
use lean_types::lean::setup::{Import, ImportApi as _};
use slean_olean_abi::reader::Imported;

/// How a module imports another one: `import all`, `public import`, `meta import`.
#[derive(Clone, Copy, Debug)]
pub struct How {
    pub all: bool,
    pub exported: bool,
    pub meta: bool,
}

impl From<&Import> for How {
    fn from(i: &Import) -> How {
        How {
            all: i.import_all(),
            exported: i.is_exported(),
            meta: i.is_meta(),
        }
    }
}

impl From<&Imported> for How {
    fn from(i: &Imported) -> How {
        How {
            all: i.import_all,
            exported: i.is_exported,
            meta: i.is_meta,
        }
    }
}

/// The import that asks: at which level, and whether it's `leanir`'s, which takes the signatures of the code of each module that it
/// takes the data of (`loadIRSig`).
#[derive(Clone, Copy, Debug)]
pub struct Asks {
    pub level: OLeanLevel,
    pub signatures: bool,
}

/// What an import takes of a module.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Takes {
    /// `importAll`: its private information as well.
    pub all: bool,
    /// `isExported`: into the public scope.
    pub exported: bool,
    /// `needsData`: its `.olean` parts. Of a module that's reached for its code alone, none is read.
    pub data: bool,
    /// `needsIRTrans`: its code, and that of all that it imports.
    pub code_below: bool,
}

impl Takes {
    /// What the import's own imports are gone through with, `exported` into the public scope.
    pub fn at_first(exported: bool) -> Takes {
        Takes {
            all: true,
            exported,
            data: true,
            code_below: false,
        }
    }

    /// What's taken of a module that one imports as `how` says of which this is taken; `None` where that's nothing at all.
    pub fn below(self, how: How, asks: Asks) -> Option<Takes> {
        let data = self.data && (how.exported || self.all);
        let below = Takes {
            all: asks.level as u8 == OLeanLevel::Private as u8 || self.all && how.all,
            exported: self.exported && how.exported,
            data,
            code_below: self.code_below || !asks.signatures && data && how.meta,
        };
        (data || below.code_at_first(asks)).then_some(below)
    }

    /// `needsIR` where the import comes to the module the first time.
    pub fn code_at_first(self, asks: Asks) -> bool {
        self.code_again(asks) || asks.level as u8 > OLeanLevel::Exported as u8
    }

    /// `needsIR` where it had come to the module before.
    pub fn code_again(self, asks: Asks) -> bool {
        self.code_below || self.all || asks.signatures && self.data
    }

    /// How many parts of the module's data and of its code the import reads (spec 017 FR65), if it has as many: of the data the
    /// exported one, the server's too in the server, and the private one, with its proofs, only where all of it is taken.
    pub fn parts(self, asks: Asks) -> [usize; 2] {
        let data = match self {
            Takes { data: false, .. } => 0,
            Takes { all: true, .. } => usize::MAX,
            _ if asks.level as u8 >= OLeanLevel::Server as u8 => 2,
            _ => 1,
        };
        [
            data,
            if self.code_at_first(asks) {
                usize::MAX
            } else {
                0
            },
        ]
    }

    /// This and `other`, of a module that's come to in two ways.
    pub fn and(self, other: Takes) -> Takes {
        Takes {
            all: self.all || other.all,
            exported: self.exported || other.exported,
            data: self.data || other.data,
            code_below: self.code_below || other.code_below,
        }
    }
}
