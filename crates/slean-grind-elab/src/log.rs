//! `logAt` (`src/Lean/Log.lean`) and `CoreM`'s `MonadLog` instance (`src/Lean/CoreM.lean`,
//! Lean v4.36.0, Copyright Microsoft Corporation, Apache 2.0): the one Rust implementation lives
//! in slean-elab (`slean_elab::log_at`), re-exported here under the names this crate's ports
//! call.

pub use slean_elab::log_at::{
    log, log_at, log_error, log_error_at, log_info, log_warning, log_warning_at,
};
