//! `lake serve` of slean's toolchain: a short LSP session (initialize, open a file whose import
//! is not built, wait for its diagnostics) in which slean's `lake setup-file` builds the import.

use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn write(path: &Path, text: &str) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

fn send(stdin: &mut impl Write, msg: &Value) {
    let body = msg.to_string();
    write!(stdin, "Content-Length: {}\r\n\r\n{body}", body.len()).unwrap();
    stdin.flush().unwrap();
}

fn recv(out: &mut impl BufRead) -> Option<Value> {
    let mut len = None;
    loop {
        let mut line = String::new();
        if out.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some(n) = line.strip_prefix("Content-Length: ") {
            len = n.parse().ok();
        }
    }
    let mut body = vec![0; len?];
    out.read_exact(&mut body).ok()?;
    serde_json::from_slice(&body).ok()
}

/// spec 042 FR15: the server's answer to `initialize` is official Lean's, whole.
#[test]
fn what_the_server_says_it_can_do_is_leans() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let stock = slean_test_env::stock_toolchain().unwrap();
    let answer = |of: &Path| {
        let mut server = Command::new(of.join("bin/lean"))
            .arg("--server")
            .current_dir(std::env::temp_dir())
            .env_remove("LEAN_SYSROOT")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let mut stdin = server.stdin.take().unwrap();
        let mut stdout = BufReader::new(server.stdout.take().unwrap());
        let start = json!({"processId": null, "rootUri": null, "capabilities": {}});
        for msg in [
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": start}),
            json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
            json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": null}),
            json!({"jsonrpc": "2.0", "method": "exit", "params": null}),
        ] {
            send(&mut stdin, &msg);
        }
        let answer = recv(&mut stdout).unwrap();
        drop(stdin);
        while recv(&mut stdout).is_some() {}
        server.wait().unwrap();
        answer
    };
    let is = answer(&stock);
    assert!(
        is["result"]["capabilities"]["experimental"].is_object(),
        "{is}"
    );
    assert_eq!(answer(&toolchain), is);
}

/// spec 031 FR84: the server that slean's `lake serve` starts has `lake setup-file`
/// build what an opened file imports, as `.slean` module files, and then checks the file. (Until Dec
/// 21 the test named stock Lean's toolchain, and so tested stock Lean's server.)
#[test]
fn serve_builds_the_imports_of_an_opened_file() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let lake = toolchain.join("bin/lake");
    let root = std::env::temp_dir().join(format!("slean-serve-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    write(
        &root.join("lakefile.toml"),
        "name = \"ws\"\ndefaultTargets = [\"Ws\"]\n\n[[lean_lib]]\nname = \"Ws\"\n",
    );
    write(
        &root.join("Ws/Basic.lean"),
        "module\n\npublic def answer := 42\n",
    );
    write(&root.join("Ws.lean"), "module\n\npublic import Ws.Basic\n");
    let opened = "module\n\nimport Ws.Basic\n\nexample : Nat := answer\n";
    write(&root.join("Ws/Use.lean"), opened);
    let trace = root.join("slean-trace.txt");

    let mut child = Command::new(&lake)
        .arg("serve")
        .current_dir(&root)
        .env_remove("LEAN_SYSROOT")
        .env("SLEAN_INTERNAL_TRACE", &trace)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn lake serve");
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let root_uri = format!("file://{}", root.display());
    let file_uri = format!("{root_uri}/Ws/Use.lean");
    send(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "initialize",
                "params": {"processId": null, "rootUri": root_uri, "capabilities": {}}}),
    );
    send(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
    );
    send(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "method": "textDocument/didOpen",
                "params": {"textDocument": {"uri": file_uri, "languageId": "lean4",
                                            "version": 1, "text": opened}}}),
    );
    // The answer comes after the file's last diagnostics (spec 031 FR98).
    send(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "id": 3, "method": "textDocument/waitForDiagnostics",
                "params": {"uri": file_uri, "version": 1}}),
    );
    let start = Instant::now();
    let mut diagnostics = Vec::new();
    let mut done = false;
    while !done && start.elapsed() < Duration::from_secs(120) {
        let Some(msg) = recv(&mut stdout) else { break };
        if msg["method"] == "textDocument/publishDiagnostics" {
            diagnostics = msg["params"]["diagnostics"]
                .as_array()
                .cloned()
                .unwrap_or_default();
        }
        done = msg["id"] == 3 && msg.get("result").is_some();
    }
    send(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": null}),
    );
    send(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "method": "exit", "params": null}),
    );
    drop(stdin);
    let _ = child.wait();

    assert!(done, "the server did not finish processing the file");
    let errors: Vec<&Value> = diagnostics.iter().filter(|d| d["severity"] == 1).collect();
    assert!(errors.is_empty(), "errors: {errors:?}");
    let calls = std::fs::read_to_string(&trace).unwrap_or_default();
    // (the same file: on Windows one path of it is `\\?\D:\…\lake`, and another one `d:\…\lake.exe`)
    let is_its = |program: &Path| {
        let real = |file: &Path| file.parent().and_then(|dir| dir.canonicalize().ok());
        program.file_stem() == lake.file_stem() && real(program) == real(&lake)
    };
    let is_setup = |line: &str| {
        let call = line.split_once(" setup-file ");
        call.is_some_and(|(by, of)| is_its(Path::new(by)) && of.contains("Use.lean"))
    };
    assert!(
        calls.lines().any(is_setup),
        "{} setup-file was not called; slean's invocations:\n{calls}",
        lake.display()
    );
    let built = root.join(".lake/build/lib/lean/Ws/Basic.slean");
    assert!(built.exists(), "{}", built.display());
    let _ = std::fs::remove_dir_all(&root);
}
