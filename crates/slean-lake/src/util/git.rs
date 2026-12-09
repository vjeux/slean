//! Port of Lake's `Lake.Util.Git` (`src/lake/Lake/Util/Git.lean`): Git URL and revision helpers.
//! The repository operations, which run git, are the original's. Lake code is not under a
//! heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;

/// `Lake.Git.filterUrl?`: nothing for `git…` URLs, else the URL without a `.git` suffix.
pub fn filter_url_q(url: LString) -> LOption<LString> {
    let u = url.as_str();
    if u.starts_with("git") {
        LOption::none()
    } else if let Some(stripped) = u.strip_suffix(".git") {
        LOption::some(LString::new(stripped))
    } else {
        LOption::some(url.clone())
    }
}

fn is_full_sha1(rev: &str) -> bool {
    rev.len() == 40 && crate::util::string::is_hex(rev.as_bytes())
}

/// `Lake.Git.isFullObjectName`: 40 hex digits.
pub fn is_full_object_name(rev: &LString) -> bool {
    is_full_sha1(rev.as_str())
}

/// `Lake.GitRev.isFullSha1`: 40 hex digits.
pub fn git_rev_is_full_sha1(rev: &LString) -> bool {
    is_full_sha1(rev.as_str())
}

/// `Lake.GitRev.withRemote remote rev`: `remote/rev`.
pub fn with_remote(remote: LString, rev: &LString) -> LString {
    LString::new(&format!("{}/{}", remote.as_str(), rev.as_str()))
}
