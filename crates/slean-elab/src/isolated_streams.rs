//! `IO.FS.withIsolatedStreams` at any monad handle: slean-env's (CoreM's `wrapAsyncAsSnapshot` uses
//! it too), re-exported where the elaborator's ports name it.

#![forbid(unsafe_code)]

pub use slean_env::isolated_streams::*;
