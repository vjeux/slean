//! spec 017 FR45: modules held in `.slean` files, slean's packs, as Lake's builds see them
//! (slean-lake's, and the CDN's): whether a build keeps modules as `.slean` files and where a
//! module is held (as `lean` finds it, slean-pack's `held`). Their parts' hashes, Lake's, are
//! slean-lake's (`build::native_slean`, spec 031 FR86).

use slean_base::toolchain::Toolchain;
pub use slean_pack::held::{Held, hide};

/// Whether a build keeps modules as `.slean` files (spec 017 FR45, DEC-6: the default): unless
/// `.olean` files are asked for (`SLEAN_PACK=0`, `--olean`).
pub fn wanted(olean_only: bool) -> bool {
    !olean_only
}

/// [`wanted`] for this process's environment.
pub fn from_env() -> bool {
    wanted(slean_base::olean_only())
}

/// Whether a build with `toolchain` keeps modules as `.slean` files: [`from_env`], with this slean's own `lean`
/// ([`Toolchain::is_own`]). Another one (`LAKE_OVERRIDE_LEAN`), stock Lean's or another slean's, is asked
/// for `.olean` files, and what it writes is of its own release: its modules are Lake's to judge, as in
/// stock Lake.
pub fn from_env_for(toolchain: &Toolchain) -> bool {
    from_env() && toolchain.is_own()
}

/// Whether Lake read `--olean` among its options in this process.
static OLEAN_ASKED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 017 FR45: `lake --olean` is `SLEAN_PACK=0 lake`. Where Lake reads the option in a run that isn't one under that variable, the run ends, and
/// `lake`'s `main` (slean-driver), which asks [`olean_asked`], runs the same command again under it.
pub fn ask_for_olean() {
    OLEAN_ASKED.store(true, std::sync::atomic::Ordering::SeqCst);
}

/// Whether this command is to run again under `SLEAN_PACK=0` ([`ask_for_olean`]).
pub fn olean_asked() -> bool {
    OLEAN_ASKED.load(std::sync::atomic::Ordering::SeqCst)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR45: native mode is the default (DEC-1), and `SLEAN_PACK=0` turns it off.
    #[test]
    fn native_mode_is_the_default_and_yields_to_olean() {
        assert!(wanted(false));
        assert!(!wanted(true));
    }
}
