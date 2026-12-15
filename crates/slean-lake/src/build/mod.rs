//! `Lake.Build.*`.

pub mod actions;

slean_version::if_lt_4_37! {
    pub mod archive;

    // spec 031 FR18: slean-build's planner looks for the marker unpacking writes (it leaves a
    // workspace with an archive's precompiled library to Lake's own build).
    const _: () = {
        let (a, b) = (
            archive::ARCHIVE_MARKER.as_bytes(),
            slean_build::lake::ARCHIVE_MARKER.as_bytes(),
        );
        assert!(a.len() == b.len());
        let mut i = 0;
        while i < a.len() {
            assert!(a[i] == b[i]);
            i += 1;
        }
    };
    pub mod common;
    pub mod consts;
    pub mod context;
    pub mod context_getters;
    pub mod data;
    pub mod enum_helpers;
    pub mod facet_names;
    pub mod fetch;
    pub mod infos;
    pub mod init_facets;
    pub mod job_basic;
    pub(crate) mod job_m;
    pub mod job_monad;
    pub mod key;
    pub mod library;
    pub mod module_artifacts;
    pub mod module_imports;
    pub mod module_misc;
    pub mod native_slean;
    pub mod package;
    pub mod red_aliases;
    pub mod red_args;
    pub mod register;
    pub mod run;
    pub mod store;
    pub mod target_basic;
    pub mod target_fetch;
    pub mod targets;
    pub mod targets_fetch;
    pub mod trace;
    pub mod trace_generics;
}
