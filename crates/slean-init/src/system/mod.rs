//! `Init.System.*`, `Init.Dynamic`, `Std.Internal.*`, `Std.Sync.*`, `Std.Time.*` (runtime lane;
//! spec 002 FR29). One file per Lean module at its lean-calls path (`init/system/io.rs` for
//! `Init.System.IO`), its declarations in `ports.txt`'s `system` section. Also the Init and Std code
//! slean-rt calls back into (resolved by symbol: slean-rt links below this crate and binds to the
//! ports' C entries).

pub mod init;
pub mod lean_std;
