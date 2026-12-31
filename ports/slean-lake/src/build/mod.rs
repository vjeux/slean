//! `Lake.Build.*`.

pub mod actions;
pub(crate) mod ahead;

pub mod archive;
pub(crate) mod below;
pub(crate) mod beyond;
pub mod common;
pub mod consts;
pub mod context;
pub mod context_getters;
pub mod creating;
pub mod data;
pub(crate) mod early;
pub mod enum_helpers;
pub mod facet_names;
pub mod fetch;
pub(crate) mod finds;
pub mod in_memory;
pub mod infos;
pub mod init_facets;
pub(crate) mod inputs;
pub mod job_basic;
pub(crate) mod job_m;
pub mod job_monad;
pub(crate) mod kept;
pub mod key;
pub mod lake_workers;
pub mod library;
pub mod module_artifacts;
pub mod module_hash;
pub mod module_imports;
pub mod module_misc;

pub mod native_slean;
pub(crate) mod nobodys;
pub mod package;
pub mod red_aliases;
pub mod red_args;
pub mod register;
pub mod run;
pub mod signals;
pub mod store;
pub mod target_basic;
pub mod target_fetch;
pub mod targets;
pub mod targets_fetch;
pub mod trace;
pub mod trace_generics;
pub(crate) mod why;

/// The build this process ran ended well: the CDN's reader and the packages' directories learn it.
pub fn ended_well() {
    crate::cdn::ended_well();
    native_slean::ended_well();
}
