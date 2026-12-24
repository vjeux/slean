//! spec 015 FR101: what one initializer did to reference cells and other objects with a state (promises, locks), as the runtime
//! sees it (`init_watch`) and slean-ir, which doesn't need the runtime, keeps it with the value that it gave.

/// What one initializer did to objects with a state (`init_watch::one_initializer`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Did {
    /// The initializer's number, which no other one of the process has: by it the runtime knows what it made.
    pub number: u64,
    /// Whether it changed one that it didn't make, but for the registries.
    pub wrote: bool,
    /// Whether it wrote into a registry (`init_watch::exempt`): it registered something by a name, as an option, an attribute
    /// or an extension.
    pub registered: bool,
}
