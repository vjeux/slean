//! spec 042 FR4: the replicas of a fork server's pristine zygote, which fork the runs of headers
//! asked for the first time: how many it keeps, when it builds a header's parts before answering
//! the run, and when a replica takes no more runs. std only (tests/replicas.rs includes it).

/// The replicas a fork server's pristine zygote keeps on a machine of `processors`: a pristine
/// zygote holding the parts of a Mathlib build forks in ~60-100 ms (the copy of its page tables),
/// and forking every header's first run itself bounded a cold build of Mathlib on 62 lanes to one
/// run every 96 ms (perf-daemon, Dec 18: 880 s, stock 548 s). Replicas fork those runs side by
/// side: one for each 8 processors, from 1 to 8 (a build's lanes, one a processor, each start a
/// run about every 1.3 s, and a fork takes up to 0.1 s).
pub fn replica_count(processors: usize) -> usize {
    (processors / 8).clamp(1, 8)
}

/// The runs a replica takes before the pristine zygote replaces it with a fresh one (forked from
/// it then): a replica builds itself the parts its runs import that the pristine zygote built
/// after forking it, and the pristine zygote's memo grows during a cold build.
pub const REPLICA_RUNS: usize = 64;

/// The most modules a replica builds the parts of itself before it takes no more runs (it ends
/// once its runs did, and the pristine zygote forks a fresh one, which shares what the pristine
/// zygote built since): when replicas kept what they built for [`REPLICA_RUNS`] runs, each held
/// its own copy of what a cold build's runs import (FLT's build at 16 lanes on 174 processors,
/// 8 replicas: 66 GiB of memory at its peak, against 22 GiB when the pristine zygote forked every
/// run). The pristine zygote builds a header's lacking parts before answering its run when they
/// are this many or more (a cold build's first runs each import much of Mathlib): the replica
/// forking that run then lacks none.
pub const REPLICA_LAG: usize = 64;

/// Whether the pristine zygote builds the parts of the `lacking` modules a header imports before
/// it answers the header's run (else after, the run answered first).
pub fn builds_first(lacking: usize) -> bool {
    lacking >= REPLICA_LAG
}

/// Whether a replica that built the parts of `built` modules itself since it was forked takes
/// more runs.
pub fn takes_runs(built: usize) -> bool {
    built < REPLICA_LAG
}
