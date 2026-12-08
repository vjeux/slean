//! Run-time switches (ELABORATOR.md §3.1):
//! - `SLEAN_META=off|exact|check|fast` (default `exact`): `off` runs Lean's own functions
//!   everywhere, `check` runs both the original and the replacement on every call and compares
//!   results, states and heartbeats (§3.5), `fast` enables the fast backend (§3.4).
//! - `SLEAN_META_OFF=whnf,inferType,...`: functions that keep Lean's implementation, to bisect a
//!   difference.
//! - `SLEAN_META_CHECK=whnf,...`: in `check` mode, the functions to check (default: all).

use std::sync::OnceLock;

/// How a replaced function runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Lean's own implementation.
    Off,
    /// The replacement, exact.
    Exact,
    /// Both, compared call by call; the original's result is used.
    Check,
    /// The replacement's fast backend.
    Fast,
}

/// The switches, as read from the environment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    pub mode: Mode,
    pub off: Vec<String>,
    pub check: Option<Vec<String>>,
}

fn list(v: Option<&str>) -> Vec<String> {
    v.unwrap_or("")
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect()
}

impl Config {
    /// Parses the three variables; an unknown mode is an error rather than a silent default.
    pub fn parse(
        mode: Option<&str>,
        off: Option<&str>,
        check: Option<&str>,
    ) -> Result<Config, String> {
        let mode = match mode.map(str::trim) {
            None | Some("") | Some("exact") => Mode::Exact,
            Some("off") => Mode::Off,
            Some("check") => Mode::Check,
            Some("fast") => Mode::Fast,
            Some(m) => {
                return Err(format!(
                    "SLEAN_META={m}: expected off, exact, check or fast"
                ));
            }
        };
        Ok(Config {
            mode,
            off: list(off),
            check: check.map(|c| list(Some(c))),
        })
    }

    /// The mode of one replaced function (named as in ELABORATOR.md: `whnf`, `inferType`, ...).
    pub fn mode_of(&self, function: &str) -> Mode {
        if self.mode == Mode::Off || self.off.iter().any(|f| f == function) {
            return Mode::Off;
        }
        if self.mode == Mode::Check
            && let Some(only) = &self.check
            && !only.iter().any(|f| f == function)
        {
            return Mode::Exact;
        }
        self.mode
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
            var("SLEAN_META_CHECK").as_deref(),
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
        let c = Config::parse(None, None, None).unwrap();
        assert_eq!(c.mode_of("whnf"), Mode::Exact);
    }

    #[test]
    fn per_function_switches() {
        let c = Config::parse(Some("check"), Some("simp"), Some("whnf,inferType")).unwrap();
        assert_eq!(c.mode_of("whnf"), Mode::Check);
        assert_eq!(c.mode_of("isDefEq"), Mode::Exact);
        assert_eq!(c.mode_of("simp"), Mode::Off);
        let c = Config::parse(Some("off"), None, None).unwrap();
        assert_eq!(c.mode_of("whnf"), Mode::Off);
        let c = Config::parse(Some("fast"), Some(" whnf , "), None).unwrap();
        assert_eq!(c.mode_of("whnf"), Mode::Off);
        assert_eq!(c.mode_of("isDefEq"), Mode::Fast);
    }

    #[test]
    fn unknown_mode_is_an_error() {
        assert!(Config::parse(Some("quick"), None, None).is_err());
    }
}
