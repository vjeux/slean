//! slean-reuse's unit tests, one module for each source file. They link as slean's binary does: what this crate asks of slean-lean has C entries that crates above it define.

use slean_cadical as _;
use slean_frontend as _;
use slean_init as _;
use slean_rt as _;

mod fast;
mod fast_report;
mod lean;
