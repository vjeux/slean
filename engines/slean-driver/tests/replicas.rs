//! spec 042 FR4: the replicas of a fork server's pristine zygote. The module is included on its
//! own (std only), so this test needs no Lean runtime.

#[path = "../src/replicas.rs"]
mod replicas;

use replicas::{REPLICA_LAG, builds_first, replica_count, takes_runs};

/// spec 042 FR4: one replica for each 8 processors, from 1 to 8; a header lacking the parts of
/// `REPLICA_LAG` modules or more has them built by the pristine zygote before its run is answered
/// (the replica forking it then lacks none), fewer after; and a replica that built the parts of
/// `REPLICA_LAG` modules itself takes no more runs, so that no replica keeps its own copy of what
/// a cold build's runs import (FLT on 174 processors: 66 GiB at its peak when they did).
#[test]
fn replicas_build_little_and_the_pristine_zygote_builds_large_closures_first() {
    assert_eq!(replica_count(1), 1);
    assert_eq!(replica_count(40), 5);
    assert_eq!(replica_count(174), 8);
    assert!(!builds_first(0));
    assert!(!builds_first(REPLICA_LAG - 1));
    assert!(builds_first(REPLICA_LAG));
    assert!(builds_first(5000));
    assert!(takes_runs(0));
    assert!(takes_runs(REPLICA_LAG - 1));
    assert!(!takes_runs(REPLICA_LAG));
}
