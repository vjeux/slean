//! Port of Lake's `Lake.Config.Env` (`src/lake/Lake/Config/Env.lean`): the user's home and cache
//! directories. `Env.compute`, which assembles the whole environment structure, and the rest of
//! the module are the original's. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn get_env(var: &str) -> std::option::Option<String> {
    lean_calls::init::system::io::get_env(&LString::new(var))
        .get()
        .map(|s| s.as_str().to_string())
}

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

/// `p / sub` (`mkFilePath [p, sub]`).
fn join(p: &str, sub: &str) -> String {
    format!("{p}/{sub}")
}

fn user_home() -> std::option::Option<String> {
    if cfg!(windows) {
        let drive = get_env("HOMEDRIVE")?;
        let home = get_env("HOMEPATH")?;
        Some(format!("{drive}{home}"))
    } else {
        get_env("HOME")
    }
}

/// `Lake.getUserHome?`: `HOME` (`HOMEDRIVE` and `HOMEPATH` on Windows).
pub fn get_user_home_q() -> LOption<FilePath> {
    LOption::from_option(user_home().map(|h| path(&h)))
}

fn system_cache_home(user_home: std::option::Option<String>) -> std::option::Option<String> {
    get_env("XDG_CACHE_HOME").or_else(|| user_home.map(|h| join(&h, ".cache")))
}

/// `Lake.getSystemCacheHomeAux?`: `XDG_CACHE_HOME`, else `userHome / ".cache"`.
pub fn get_system_cache_home_aux_q(user_home: LOption<FilePath>) -> LOption<FilePath> {
    let home = user_home.get().map(|h| h.to_string().as_str().to_string());
    LOption::from_option(system_cache_home(home).map(|h| path(&h)))
}

/// `Lake.getSystemCacheHome?`: `XDG_CACHE_HOME`, else the user's home's `.cache`.
pub fn get_system_cache_home_q() -> LOption<FilePath> {
    if let Some(c) = get_env("XDG_CACHE_HOME") {
        return LOption::some(path(&c));
    }
    LOption::from_option(user_home().map(|h| path(&join(&h, ".cache"))))
}
