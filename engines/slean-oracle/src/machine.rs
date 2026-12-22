//! The machine's state for timing measurements (spec 004 FR7): timing refuses to start on a
//! loaded machine, and every measured run records the load next to its major page faults.

/// The 1-minute load average (`/proc/loadavg`), if the system has one.
pub fn load_average() -> Option<f64> {
    std::fs::read_to_string("/proc/loadavg")
        .ok()?
        .split_whitespace()
        .next()?
        .parse()
        .ok()
}

/// The logical CPUs available to this process.
pub fn cpus() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

/// The 1-minute load above which a machine counts as busy: an eighth of its CPUs, at least 2.
pub fn busy_limit(cpus: usize) -> f64 {
    (cpus as f64 / 8.0).max(2.0)
}

/// Whether a load makes the machine too busy for timing.
pub fn is_busy(load: f64, cpus: usize) -> bool {
    load > busy_limit(cpus)
}

/// Refuses `what` on a busy machine unless `busy_ok`; returns the load at the start (for the
/// report) when known.
pub fn refuse_if_busy(what: &str, why: &str, busy_ok: bool) -> Result<Option<f64>, String> {
    let n = cpus();
    let load = load_average();
    if let Some(l) = load
        && is_busy(l, n)
        && !busy_ok
    {
        return Err(format!(
            "the machine is busy (1-minute load {l:.1} on {n} CPUs, above {:.1}): {what} {why}; wait for a quiet machine or pass --busy-ok",
            busy_limit(n)
        ));
    }
    Ok(load)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR7: timing refuses a machine whose 1-minute load is above max(2, CPUs/8).
    #[test]
    fn busy_check_refuses_a_loaded_machine() {
        assert_eq!(busy_limit(40), 5.0);
        assert_eq!(busy_limit(8), 2.0);
        assert!(is_busy(6.5, 40));
        assert!(!is_busy(4.9, 40));
        assert!(is_busy(2.1, 8));
        assert!(!is_busy(2.0, 8));
        // The check itself: on this machine either it passes and reports the load, or it
        // refuses with the load and the limit; --busy-ok always passes.
        match refuse_if_busy("timing", "would measure noise", false) {
            Ok(load) => assert!(load.is_none_or(|l| !is_busy(l, cpus()))),
            Err(e) => assert!(e.contains("busy") && e.contains("--busy-ok"), "{e}"),
        }
        assert!(refuse_if_busy("timing", "would measure noise", true).is_ok());
    }
}
