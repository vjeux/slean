//! The platforms that slean's releases are for (spec 035 FR3), and which of them this run makes files for: this machine's, or
//! the one that `--platform` names (FR42, [`crate::kit`]).

use std::sync::OnceLock;

/// A platform that a release has an archive for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Platform {
    Linux,
    LinuxAarch64,
    Darwin,
    DarwinAarch64,
    Windows,
}

impl Platform {
    pub const ALL: [Platform; 5] = [
        Platform::Linux,
        Platform::LinuxAarch64,
        Platform::Darwin,
        Platform::DarwinAarch64,
        Platform::Windows,
    ];

    /// elan 4.5.0's informal target (`manifestation.rs`).
    pub fn informal(self) -> &'static str {
        match self {
            Platform::Linux => "linux",
            Platform::LinuxAarch64 => "linux_aarch64",
            Platform::Darwin => "darwin",
            Platform::DarwinAarch64 => "darwin_aarch64",
            Platform::Windows => "windows",
        }
    }

    /// What elan looks for in an asset name: `<informal target>.`.
    pub fn needle(self) -> String {
        format!("{}.", self.informal())
    }

    pub fn parse(s: &str) -> Option<Platform> {
        Platform::ALL.into_iter().find(|p| p.informal() == s)
    }

    /// This machine's.
    pub fn host() -> Option<Platform> {
        let here = (std::env::consts::OS, std::env::consts::ARCH);
        Platform::ALL.into_iter().find(|p| p.system() == here)
    }

    /// Its system and its processor, as Rust calls them (`std::env::consts::{OS, ARCH}`).
    pub const fn system(self) -> (&'static str, &'static str) {
        match self {
            Platform::Linux => ("linux", "x86_64"),
            Platform::LinuxAarch64 => ("linux", "aarch64"),
            Platform::Darwin => ("macos", "x86_64"),
            Platform::DarwinAarch64 => ("macos", "aarch64"),
            Platform::Windows => ("windows", "x86_64"),
        }
    }

    /// Rust's name for it (spec 035 FR3, FR7, FR11).
    pub const fn triple(self) -> &'static str {
        match self {
            Platform::Linux => "x86_64-unknown-linux-gnu",
            Platform::LinuxAarch64 => "aarch64-unknown-linux-gnu",
            Platform::Darwin => "x86_64-apple-darwin",
            Platform::DarwinAarch64 => "aarch64-apple-darwin",
            Platform::Windows => "x86_64-pc-windows-gnullvm",
        }
    }

    pub const fn is_linux(self) -> bool {
        matches!(self, Platform::Linux | Platform::LinuxAarch64)
    }

    pub const fn is_mac(self) -> bool {
        matches!(self, Platform::Darwin | Platform::DarwinAarch64)
    }

    pub const fn is_windows(self) -> bool {
        matches!(self, Platform::Windows)
    }

    pub const fn is_x86_64(self) -> bool {
        matches!(self, Platform::Linux | Platform::Darwin | Platform::Windows)
    }

    /// The file name of the program `name`.
    pub fn program(self, name: &str) -> String {
        format!("{name}{}", if self.is_windows() { ".exe" } else { "" })
    }
}

/// The variable that tells a build's own processes (the linker's wrapper) what [`make_for`] was told.
const MADE_FOR: &str = "SLEAN_INTERNAL_PLATFORM";

static GIVEN: OnceLock<Platform> = OnceLock::new();

/// Makes files for the platform `name` from now on, and so do the processes that this one starts. Before anything has asked.
pub fn make_for(name: &str) -> Result<(), String> {
    let platform = Platform::parse(name).ok_or_else(|| {
        let all = Platform::ALL.map(Platform::informal).join(", ");
        format!("--platform {name}: one of {all}")
    })?;
    if GIVEN.set(platform).is_err() && made_for() != platform {
        return Err(format!(
            "--platform {name}: this run makes files for {} already",
            made_for().informal()
        ));
    }
    Ok(())
}

/// The platform that this run makes files for: the one that it was told ([`make_for`]), or this machine's. (A machine that no
/// release is for makes them as x86-64's Linux does.)
pub fn made_for() -> Platform {
    *GIVEN.get_or_init(|| {
        let told = std::env::var(MADE_FOR).ok();
        let told = told.and_then(|name| Platform::parse(&name));
        told.or_else(Platform::host).unwrap_or(Platform::Linux)
    })
}

/// Whether that is another one than this machine's, whose programs don't run here.
pub fn is_elsewhere() -> bool {
    Platform::host().is_some_and(|host| host != made_for())
}

/// The variables for a build's own processes: what [`make_for`] was told.
pub fn told() -> [(&'static str, &'static str); 1] {
    [(MADE_FOR, made_for().informal())]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR3, FR42: each platform has a name of its own, and no name another one's in it that elan would take first; and a
    /// run makes files for this machine's unless it's told otherwise.
    #[test]
    fn each_platform_is_one_of_five() {
        for p in Platform::ALL {
            assert_eq!(Platform::parse(p.informal()), Some(p));
            let (os, arch) = p.system();
            let os = if os == "macos" { "apple" } else { os };
            assert!(p.triple().starts_with(arch) && p.triple().contains(os));
            assert_eq!(
                [p.is_linux(), p.is_mac(), p.is_windows()]
                    .map(u8::from)
                    .iter()
                    .sum::<u8>(),
                1
            );
        }
        assert_eq!(Platform::Windows.program("lean"), "lean.exe");
        assert_eq!(Platform::Darwin.program("lean"), "lean");
        if let Some(host) = Platform::host() {
            assert_eq!((made_for(), is_elsewhere()), (host, false));
            assert!(make_for("windows_aarch64").is_err() && make_for(host.informal()).is_ok());
        }
    }
}
