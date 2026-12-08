//! Run-time switches (ELABORATOR.md §3.1):
//! - `SLEAN_META=off|exact|fast` (default `exact`): `off` runs Lean's own functions everywhere,
//!   `exact` the replacements that reproduce Lean exactly, `fast` also the algorithmic changes.
//! - `SLEAN_META_OFF=instantiateLevelParams,...`: functions that keep Lean's implementation, to
//!   bisect a difference.
//!
//! Cross-checking each replacement against Lean's implementation, call by call, is
//! `SLEAN_CROSSCHECK=1` (slean-leanobj's `crosscheck`, shared with the frontend's ports).

use std::sync::OnceLock;

/// How a replaced function runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Lean's own implementation.
    Off,
    /// The replacement, exact.
    Exact,
    /// The replacement with its fast-mode changes.
    Fast,
}

/// The switches, as read from the environment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    pub mode: Mode,
    pub off: Vec<String>,
}

impl Config {
    /// Parses the two variables; an unknown mode is an error rather than a silent default.
    pub fn parse(mode: Option<&str>, off: Option<&str>) -> Result<Config, String> {
        let mode = match mode.map(str::trim) {
            None | Some("") | Some("exact") => Mode::Exact,
            Some("off") => Mode::Off,
            Some("fast") => Mode::Fast,
            Some(m) => return Err(format!("SLEAN_META={m}: expected off, exact or fast")),
        };
        let off = off
            .unwrap_or("")
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect();
        Ok(Config { mode, off })
    }

    /// The mode of one replaced function (named as in ELABORATOR.md: `instantiateLevelParams`,
    /// `whnf`, ...).
    pub fn mode_of(&self, function: &str) -> Mode {
        if self.mode == Mode::Off || self.off.iter().any(|f| f == function) {
            Mode::Off
        } else {
            self.mode
        }
    }
}

/// The process-wide configuration, read once. An invalid `SLEAN_META` aborts: running in a mode
/// other than the one asked for would make every measurement and comparison wrong.
pub fn config() -> &'static Config {
    static CONFIG: OnceLock<Config> = OnceLock::new();
    CONFIG.get_or_init(|| {
        let var = |k: &str| std::env::var(k).ok();
        match Config::parse(
            var("SLEAN_META").as_deref(),
            var("SLEAN_META_OFF").as_deref(),
        ) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("slean: {e}");
                std::process::abort();
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_is_exact() {
        let c = Config::parse(None, None).unwrap();
        assert_eq!(c.mode_of("whnf"), Mode::Exact);
    }

    #[test]
    fn per_function_switches() {
        let c = Config::parse(Some("fast"), Some(" whnf , ")).unwrap();
        assert_eq!(c.mode_of("whnf"), Mode::Off);
        assert_eq!(c.mode_of("isDefEq"), Mode::Fast);
        let c = Config::parse(Some("off"), None).unwrap();
        assert_eq!(c.mode_of("whnf"), Mode::Off);
    }

    #[test]
    fn unknown_mode_is_an_error() {
        assert!(Config::parse(Some("quick"), None).is_err());
    }
}
