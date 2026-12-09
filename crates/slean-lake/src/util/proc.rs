//! Port of Lake's `Lake.Util.Proc` (`src/lake/Lake/Util/Proc.lean`): the command log line of a
//! process. Running processes (`rawProc`, `proc`, `captureProc`, ...) is the original's. Lake
//! code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;
use lean_types::containers::{OptionApi, ProdApi};
use lean_types::init::system::file_path::FilePathApi;
use lean_types::init::system::io::{SpawnArgs, SpawnArgsApi};

/// `Lake.mkCmdLog args`: `{cwd}> {env}{cmd args}`, each variable as `K=V ` (`PATH ` alone, as it
/// is too big), the working directory `.` when unset.
pub fn mk_cmd_log(args: SpawnArgs) -> LString {
    let mut env = String::new();
    for kv in args.env().iter() {
        let k = kv.fst().as_str();
        if k == "PATH" {
            env.push_str("PATH ");
        } else {
            let v = kv.snd().get().map_or("", |v| v.as_str());
            env.push_str(&format!("{k}={v} "));
        }
    }
    let mut cmd = args.cmd().as_str().to_string();
    for a in args.args().iter() {
        cmd.push(' ');
        cmd.push_str(a.as_str());
    }
    let cwd = args
        .cwd()
        .get()
        .map_or(".".to_string(), |p| p.to_string().as_str().to_string());
    LString::new(&format!("{cwd}> {env}{cmd}"))
}
