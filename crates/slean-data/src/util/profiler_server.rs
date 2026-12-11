//! Port of `Lean.Util.ProfilerServer` (`src/Lean/Util/ProfilerServer.lean`): serving a Firefox
//! Profiler profile over HTTP and opening it in the user's browser.

use lean_obj::{LArray, LString, Obj};
use lean_types::init::system::io::{
    SpawnArgs, SpawnArgsApi as _, Stdio, StdioConfig, StdioConfigApi as _,
};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::prelude::*;

/// `openInBrowser url`: best effort, the platform's "open this URL in the default browser"
/// command (`cmd /c start "" url`, `open url` or `xdg-open url`) with its output discarded, and
/// any error ignored (the URL is also printed for the user).
pub fn open_in_browser(url: LString) -> Result<(), IoError> {
    let (cmd, args): (&str, Vec<LString>) = if cfg!(windows) {
        (
            "cmd",
            vec![
                LString::new("/c"),
                LString::new("start"),
                LString::new(""),
                url,
            ],
        )
    } else if cfg!(target_os = "macos") {
        ("open", vec![url])
    } else {
        ("xdg-open", vec![url])
    };
    let stdio = StdioConfig::mk(Stdio::Null, Stdio::Null, Stdio::Null);
    let spawn_args = SpawnArgs::mk(
        stdio.clone(),
        LString::new(cmd),
        LArray::from_vec(args),
        lean_types::Option::none(),
        LArray::new(),
        true,
        false,
    );
    // `try … catch _ => pure ()`.
    if let Ok(child) = lean_calls::init::system::io::spawn(spawn_args) {
        let _ = lean_calls::init::system::io::child_wait(&stdio, &child);
    }
    Ok(())
}

fn _unused(_: Obj) {}
