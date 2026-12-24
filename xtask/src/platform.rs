//! The platforms that slean's releases are for (spec 035 FR3).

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
    pub fn host() -> Option<Platform> {
        match (std::env::consts::OS, std::env::consts::ARCH) {
            ("linux", "x86_64") => Some(Platform::Linux),
            ("linux", "aarch64") => Some(Platform::LinuxAarch64),
            ("macos", "x86_64") => Some(Platform::Darwin),
            ("macos", "aarch64") => Some(Platform::DarwinAarch64),
            ("windows", "x86_64") => Some(Platform::Windows),
            _ => None,
        }
    }
}
