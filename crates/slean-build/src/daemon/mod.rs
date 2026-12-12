//! The resident daemon (INCREMENTAL.md 12, spec 030 FR11-FR17): `slean daemon` keeps the Lean
//! frontend warm across invocations — imported environments and each file's command snapshots
//! in memory — and `slean File.lean` with `SLEAN_DAEMON=1` (or `slean --daemon File.lean`) is
//! served by it instead of starting cold, so an edit-check loop pays neither the import nor the
//! commands before the edit again.
//!
//! - [`client`]: routing in `slean`'s `main`, starting the daemon on demand.
//! - [`server`]: the daemon's accept loop, with output relayed to the client.
//! - [`cache`]: which snapshot a request starts from, and when one is stale.
//! - [`args`]: the command lines the daemon serves; everything else runs cold.
//! - [`key`]: one daemon per slean binary and environment.
//! - [`protocol`]: the frames on the socket.
//!
//! The Lean side (an [`server::Engine`] running Lean's language processor with the previous
//! snapshot, as the language server's file worker does) is in slean-cli, which links Lean's
//! frontend; this crate stays independent of it.

pub mod args;
pub mod cache;
pub mod client;
pub mod fast;
pub mod key;
pub mod protocol;
pub mod server;
