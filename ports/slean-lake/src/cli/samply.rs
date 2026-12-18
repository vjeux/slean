//! Port of Lake's `Lake.CLI.Samply` (`src/lake/Lake/CLI/Samply.lean`): `lake samply`, which
//! profiles a Lean executable with samply and demangles the profile's Lean names for the Firefox
//! Profiler. Lake code is not under a heartbeat budget.
//!
//! The JSON reads mirror `Json.getObjValAs?` at the types the original names: the value at the key
//! (`null` when absent, `getObjValD`) decoded by `FromJson`, whose array instance reports `expected
//! JSON array, got '<j.pretty>'`.

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::Prod;
use lean_types::containers::{BoxedApi, ListApi, OptionApi, ProdApi};
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::{
    Child, OutputApi, SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi,
};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::{Json, JsonApi};

lean_obj::import! {
    /// `Lean.Name.Demangle.demangleSymbol`
    fn demangle_symbol(s: LString) -> LOption<LString> = "l_Lean_Name_Demangle_demangleSymbol";
}

/// `throw <| IO.userError msg`.
fn user_error<T>(msg: &str) -> Result<T, IoError> {
    Err(slean_init::system::init::system::io_error::user_error(
        LString::new(msg),
    ))
}

/// `IO.ofExcept` of a decoding result.
fn of_except<T>(r: Result<T, String>) -> Result<T, IoError> {
    r.or_else(|e| user_error(&e))
}

/// An `Except String α` as a result.
fn except<T: Value + Clone>(e: Except<LString, T>) -> Result<T, String> {
    match e.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
    }
}

/// `toString j` (`Json.pretty` at width 80).
fn json_string(j: &Json) -> String {
    slean_lean::data::data::json::pretty(j.clone(), &Nat::from_u64(80))
        .as_str()
        .to_string()
}

/// `Array.fromJson?` with the element decoder.
fn array_from_json<T>(j: Json, f: impl Fn(Json) -> Result<T, String>) -> Result<Vec<T>, String> {
    let c = j.as_obj().ctor();
    match c {
        // `Json.arr` (constructor 4)
        Some(c) if c.tag() == 4 => LArray::<Json>::cast_ref(c.field(0))
            .iter()
            .map(|e| f(e.clone()))
            .collect(),
        _ => Err(format!("expected JSON array, got '{}'", json_string(&j))),
    }
}

/// `j.getObjValAs? (Array Json) k`.
fn get_arr(j: &Json, k: &str) -> Result<Vec<Json>, String> {
    array_from_json(
        slean_lean::data::data::json::get_obj_val_d(j.clone(), &LString::new(k)),
        Ok,
    )
}

/// `j.getObjValAs? (Array Nat) k`.
fn get_nat_arr(j: &Json, k: &str) -> Result<Vec<Nat>, String> {
    array_from_json(
        slean_lean::data::data::json::get_obj_val_d(j.clone(), &LString::new(k)),
        |e| except(slean_lean::data::data::json::get_nat_q(e)),
    )
}

/// `j.getObjValAs? String k`.
fn get_str(j: &Json, k: &str) -> Result<LString, String> {
    except(slean_lean::data::data::json::get_str_q(
        slean_lean::data::data::json::get_obj_val_d(j.clone(), &LString::new(k)),
    ))
}

/// `j.getObjVal? k`.
fn get_val(j: &Json, k: &str) -> Result<Json, String> {
    except(slean_lean::data::data::json::get_obj_val_q(
        j.clone(),
        &LString::new(k),
    ))
}

/// `j.getNat?.toOption`.
fn nat_opt(j: &Json) -> Option<Nat> {
    except(slean_lean::data::data::json::get_nat_q(j.clone())).ok()
}

/// `Json.arr`.
fn arr(v: Vec<Json>) -> Json {
    Json::arr(LArray::from_vec(v))
}

/// `toJson n` of a natural number.
fn nat_json(n: Nat) -> Json {
    Json::num(slean_lean::data::data::json::from_nat(n))
}

/// `Lake.Samply.requireCmd cmd installHint` (private): whether a command is on `PATH`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Samply.0.Lake.Samply.requireCmd",
    io,
    boxed,
    types(ret = "()")
)]
pub fn require_cmd(cmd: &LString, install_hint: &LString) -> Result<Obj, IoError> {
    let args = crate::util::proc::spawn_args(
        "sh",
        &["-c".to_string(), format!("command -v {}", cmd.as_str())],
        None,
        vec![],
    );
    let result = slean_init::system::init::system::io::output(args, LOption::none())?;
    if result.exit_code() != 0 {
        return user_error(&format!(
            "'{}' not found. {}",
            cmd.as_str(),
            install_hint.as_str()
        ));
    }
    Ok(Obj::boxed(0))
}

/// `Lake.Samply.shellQuote s` (private): `s` as a POSIX single-quoted shell argument.
#[lean_obj::lean_export("_private.Lake.CLI.Samply.0.Lake.Samply.shellQuote")]
pub fn shell_quote(s: LString) -> LString {
    LString::new(&format!("'{}'", s.as_str().replace('\'', "'\\''")))
}

/// `Lake.Samply.extractToken output port` (private): the token of the server URL samply logs
/// (`http://127.0.0.1:{port}/{token}/...`, percent-encoded).
#[lean_obj::lean_export("_private.Lake.CLI.Samply.0.Lake.Samply.extractToken")]
pub fn extract_token(output: LString, port: Nat) -> LOption<LString> {
    let decoded = slean_init::system::init::system::uri::unescape_uri(output);
    let server_url = format!("http://127.0.0.1:{port}/");
    let Some(i) = decoded.as_str().find(&server_url) else {
        return LOption::none();
    };
    let suffix = &decoded.as_str()[i + server_url.len()..];
    // `Char.isAlphanum`: ASCII letters and digits.
    let token: String = suffix
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric())
        .collect();
    if token.is_empty() {
        LOption::none()
    } else {
        LOption::some(LString::new(&token))
    }
}

/// `Lake.Samply.waitForServer logFile proc port timeoutMs` (private): the server's token, once
/// its log shows the URL.
#[lean_obj::lean_export("_private.Lake.CLI.Samply.0.Lake.Samply.waitForServer", io, boxed)]
pub fn wait_for_server(
    cfg: &StdioConfig,
    log_file: &LString,
    proc: &Child,
    port: Nat,
    timeout_ms: &Nat,
) -> Result<LString, IoError> {
    let start = lean_types::externs::init::system::io::mono_ms_now();
    let log = FilePath::mk(log_file.clone());
    loop {
        let now = lean_types::externs::init::system::io::mono_ms_now();
        // `now - start` (truncated) `> timeoutMs`; monotonic milliseconds fit in 64 bits
        let elapsed = now
            .to_u64()
            .unwrap_or(u64::MAX)
            .saturating_sub(start.to_u64().unwrap_or(u64::MAX));
        if timeout_ms.to_u64().is_some_and(|t| elapsed > t) {
            return user_error("timeout waiting for samply server to start");
        }
        if let Some(code) = lean_types::externs::init::system::io::try_wait(cfg, proc)?
            .get()
            .cloned()
        {
            let contents = slean_init::system::init::system::io::read_file(&log)?;
            return user_error(&format!(
                "samply exited with code {}:\n{}",
                code.get(),
                contents.as_str()
            ));
        }
        if let Some(token) = extract_token(
            slean_init::system::init::system::io::read_file(&log)?,
            port.clone(),
        )
        .get()
        .cloned()
        {
            return Ok(token);
        }
        drop(slean_init::system::init::system::io::sleep(200));
    }
}

/// `Lake.Samply.buildSymbolicationRequest profile` (private): one stack per thread, with a
/// parallel array mapping each requested frame to its function.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Samply.0.Lake.Samply.buildSymbolicationRequest",
    io,
    boxed
)]
pub fn build_symbolication_request(
    profile: Json,
) -> Result<Prod<Json, LArray<LArray<Nat>>>, IoError> {
    let libs = of_except(get_arr(&profile, "libs"))?;
    let mut memory_map = Vec::new();
    for lib in &libs {
        let debug_name = of_except(get_str(lib, "debugName"))?;
        let breakpad_id = of_except(get_str(lib, "breakpadId"))?;
        memory_map.push(arr(vec![Json::str(debug_name), Json::str(breakpad_id)]));
    }
    let threads = of_except(get_arr(&profile, "threads"))?;
    let mut stacks = Vec::new();
    let mut func_maps = Vec::new();
    for thread in &threads {
        let ft = of_except(get_val(thread, "frameTable"))?;
        let func_t = of_except(get_val(thread, "funcTable"))?;
        let rt = of_except(get_val(thread, "resourceTable"))?;
        let funcs = of_except(get_nat_arr(&ft, "func"))?;
        let addresses = of_except(get_arr(&ft, "address"))?;
        let resources = of_except(get_arr(&func_t, "resource"))?;
        let lib_indices = of_except(get_arr(&rt, "lib"))?;
        let mut seen = std::collections::BTreeSet::new();
        let mut frames = Vec::new();
        let mut func_map = Vec::new();
        // `for funcIdx in funcs, address in addresses`: the shorter of the two
        for (func_idx, address) in funcs.iter().zip(addresses.iter()) {
            if seen.contains(func_idx) {
                continue;
            }
            // Negative indices and addresses denote labels or frames without native code.
            let entry = (|| {
                let address = nat_opt(address)?;
                let res_idx = resources
                    .get(func_idx.to_u64()? as usize)
                    .and_then(nat_opt)?;
                let lib_idx = lib_indices
                    .get(res_idx.to_u64()? as usize)
                    .and_then(nat_opt)?;
                (lib_idx < Nat::from_u64(libs.len() as u64)).then_some((lib_idx, address))
            })();
            let Some((lib_idx, address)) = entry else {
                continue;
            };
            seen.insert(func_idx.clone());
            frames.push(arr(vec![nat_json(lib_idx), nat_json(address)]));
            func_map.push(func_idx.clone());
        }
        stacks.push(arr(frames));
        func_maps.push(LArray::from_vec(func_map));
    }
    let req = slean_lean::data::data::json::mk_obj(&lean_types::List::from_vec(vec![
        Prod::new(LString::new("memoryMap"), arr(memory_map)),
        Prod::new(LString::new("stacks"), arr(stacks)),
    ]));
    Ok(Prod::new(req, LArray::from_vec(func_maps)))
}

/// `Lake.Samply.applySymbols profile response funcMaps` (private): each thread's function names
/// updated, leaving shared strings (e.g. marker labels) intact.
#[lean_obj::lean_export("_private.Lake.CLI.Samply.0.Lake.Samply.applySymbols", io, boxed)]
pub fn apply_symbols(
    profile: Json,
    response: Json,
    func_maps: &LArray<LArray<Nat>>,
) -> Result<Json, IoError> {
    let results = of_except(get_arr(&response, "results"))?;
    let Some(result) = results.first() else {
        return user_error("symbolication returned no results");
    };
    let stacks = of_except(array_from_json(
        slean_lean::data::data::json::get_obj_val_d(result.clone(), &LString::new("stacks")),
        |s| array_from_json(s, Ok),
    ))?;
    let threads = of_except(get_arr(&profile, "threads"))?;
    if !(stacks.len() == threads.len() && func_maps.len() == threads.len()) {
        return user_error("symbolication returned the wrong number of stacks");
    }
    let mut new_threads = Vec::new();
    for (i, thread) in threads.iter().enumerate() {
        let frames = &stacks[i];
        let func_map = func_maps
            .get(i)
            .expect("checked: one function map per thread");
        if frames.len() != func_map.len() {
            return user_error("symbolication returned the wrong number of frames");
        }
        let func_t = of_except(get_val(thread, "funcTable"))?;
        let mut names = of_except(get_nat_arr(&func_t, "name"))?;
        let mut strings = of_except(array_from_json(
            slean_lean::data::data::json::get_obj_val_d(
                thread.clone(),
                &LString::new("stringArray"),
            ),
            |e| except(slean_lean::data::data::json::get_str_q(e)),
        ))?;
        for (func_idx, frame) in func_map.iter().zip(frames.iter()) {
            // `frame.getStr? <|> frame.getObjValAs? String "function"`
            let name = match except(slean_lean::data::data::json::get_str_q(frame.clone())) {
                Ok(n) => n,
                Err(_) => match get_str(frame, "function") {
                    Ok(n) => n,
                    Err(_) => continue,
                },
            };
            let Some(idx) = func_idx
                .to_u64()
                .map(|n| n as usize)
                .filter(|&n| n < names.len())
            else {
                continue;
            };
            let name = demangle_symbol(name.clone()).get().cloned().unwrap_or(name);
            names[idx] = Nat::from_u64(strings.len() as u64);
            strings.push(name);
        }
        let names = arr(names.into_iter().map(nat_json).collect());
        let strings = arr(strings.into_iter().map(Json::str).collect());
        let func_t =
            slean_lean::data::data::json::set_obj_val_bang(func_t, LString::new("name"), names);
        let t = slean_lean::data::data::json::set_obj_val_bang(
            thread.clone(),
            LString::new("funcTable"),
            func_t,
        );
        new_threads.push(slean_lean::data::data::json::set_obj_val_bang(
            t,
            LString::new("stringArray"),
            strings,
        ));
    }
    // Firefox Profiler otherwise tries to symbolicate again, overwriting demangled names.
    let metadata = of_except(get_val(&profile, "meta"))?;
    let p = slean_lean::data::data::json::set_obj_val_bang(
        profile,
        LString::new("threads"),
        arr(new_threads),
    );
    let meta = slean_lean::data::data::json::set_obj_val_bang(
        metadata,
        LString::new("symbolicated"),
        Json::bool(true),
    );
    Ok(slean_lean::data::data::json::set_obj_val_bang(
        p,
        LString::new("meta"),
        meta,
    ))
}

/// `Lake.Samply.killSafe proc` (private): the child killed and waited for, errors ignored.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Samply.0.Lake.Samply.killSafe",
    io,
    boxed,
    types(ret = "()")
)]
pub fn kill_safe(cfg: &StdioConfig, proc: &Child) -> Result<Obj, IoError> {
    if lean_types::externs::init::system::io::kill(cfg, proc, true).is_ok() {
        drop(lean_types::externs::init::system::io::child_wait(cfg, proc));
    }
    Ok(Obj::boxed(0))
}

/// `Lake.Samply.splitOnDash args` (private): the arguments before and after the first `--` (all
/// of them, and none, without one).
#[lean_obj::lean_export("_private.Lake.CLI.Samply.0.Lake.Samply.splitOnDash")]
pub fn split_on_dash(args: LArray<LString>) -> Prod<LArray<LString>, LArray<LString>> {
    let v: Vec<LString> = args.iter().cloned().collect();
    match v.iter().position(|a| a.as_str() == "--") {
        Some(i) => Prod::new(
            LArray::from_vec(v[..i].to_vec()),
            LArray::from_vec(v[i + 1..].to_vec()),
        ),
        None => Prod::new(args, LArray::new()),
    }
}

/// `IO.eprintln s`.
fn eprintln(s: &str) -> Result<(), IoError> {
    let err = lean_types::externs::init::system::io::get_stderr();
    slean_init::system::init::system::io::stream_put_str_ln(err, LString::new(s)).map(drop)
}

/// `{ cmd, args, env, stdio }` spawn arguments.
fn spawn(
    cmd: &str,
    args: Vec<String>,
    env: LArray<Prod<LString, LOption<LString>>>,
    cfg: StdioConfig,
) -> SpawnArgs {
    SpawnArgs::mk(
        cfg,
        LString::new(cmd),
        LArray::from_vec(args.iter().map(|a| LString::new(a)).collect()),
        LOption::none(),
        env,
        true,
        false,
    )
}

/// `IO.Process.run args stdin?`.
fn run_proc(cmd: &str, args: Vec<String>, stdin: Option<LString>) -> Result<LString, IoError> {
    let cfg = StdioConfig::mk(Stdio::Inherit, Stdio::Inherit, Stdio::Inherit);
    slean_init::system::init::system::io::run(
        spawn(cmd, args, LArray::new(), cfg),
        LOption::from_option(stdin),
    )
}

/// `Lake.Samply.run binary passthrough outputPath? port raw serve env`: the full profiling
/// pipeline; the path of the output file.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Samply.run", io, boxed)]
pub fn run(
    binary: LString,
    passthrough: LArray<LString>,
    output_path: LOption<LString>,
    port: Nat,
    raw: bool,
    serve: bool,
    env: LArray<Prod<LString, LOption<LString>>>,
) -> Result<LString, IoError> {
    require_cmd(
        &LString::new("samply"),
        &LString::new("Install with: cargo install samply"),
    )?;
    require_cmd(
        &LString::new("gzip"),
        &LString::new("gzip is required for profile compression"),
    )?;
    if !raw {
        require_cmd(
            &LString::new("curl"),
            &LString::new("curl is required for symbolication"),
        )?;
    }
    // `IO.FS.withTempDir`: the directory removed afterwards, whatever the outcome.
    let tmp_dir = lean_types::externs::init::system::io::create_temp_dir()?;
    let r = run_in(
        &tmp_dir,
        binary,
        passthrough,
        output_path,
        port,
        raw,
        serve,
        env,
    );
    // A failing removal's error wins, as in `tryFinally`.
    slean_init::system::init::system::io::remove_dir_all(&tmp_dir)?;
    r
}

#[allow(clippy::too_many_arguments)]
fn run_in(
    tmp_dir: &FilePath,
    binary: LString,
    passthrough: LArray<LString>,
    output_path: LOption<LString>,
    port: Nat,
    raw: bool,
    serve: bool,
    env: LArray<Prod<LString, LOption<LString>>>,
) -> Result<LString, IoError> {
    // `tmpDir / p` (`System.FilePath.join`)
    let join = |p: &str| {
        slean_init::system::init::system::file_path::join(
            tmp_dir.clone(),
            FilePath::mk(LString::new(p)),
        )
    };
    let raw_profile = join("profile.json.gz").to_string().clone();
    let out = output_path.get().cloned().unwrap_or_else(|| {
        LString::new(if raw {
            "profile-raw.json.gz"
        } else {
            "profile-demangled.json.gz"
        })
    });
    let split = split_on_dash(passthrough);
    let (samply_args, prog_args) = (split.fst(), split.snd());
    eprintln("Recording profile...")?;
    let mut args = vec![
        "record".to_string(),
        "--save-only".to_string(),
        "-o".to_string(),
        raw_profile.as_str().to_string(),
    ];
    args.extend(samply_args.iter().map(|a| a.as_str().to_string()));
    args.push("--".to_string());
    args.push(binary.as_str().to_string());
    args.extend(prog_args.iter().map(|a| a.as_str().to_string()));
    let inherit = StdioConfig::mk(Stdio::Inherit, Stdio::Inherit, Stdio::Inherit);
    let recorder =
        lean_types::externs::init::system::io::spawn(spawn("samply", args, env, inherit.clone()))?;
    let exit_code = lean_types::externs::init::system::io::child_wait(&inherit, &recorder)?;
    if exit_code != 0 {
        return user_error(&format!("samply record failed (exit {exit_code})"));
    }
    let raw_path = FilePath::mk(raw_profile.clone());
    let out_path = FilePath::mk(out.clone());
    if raw {
        crate::util::io::copy_file(&raw_path, &out_path)?;
        eprintln(&format!("Raw profile: {}", out.as_str()))?;
        return Ok(out);
    }
    eprintln("Starting symbolication server...")?;
    let samply_log = join("samply.log").to_string().clone();
    slean_init::system::init::system::io::write_file(
        &FilePath::mk(samply_log.clone()),
        &LString::new(""),
    )?;
    // `exec` ensures cleanup kills samply itself, rather than just its shell.
    let script = format!(
        "exec samply load --no-open -P {port} {} >{} 2>&1",
        shell_quote(raw_profile.clone()).as_str(),
        shell_quote(samply_log.clone()).as_str()
    );
    let null = StdioConfig::mk(Stdio::Null, Stdio::Null, Stdio::Null);
    let samply_proc = lean_types::externs::init::system::io::spawn(spawn(
        "sh",
        vec!["-c".to_string(), script],
        LArray::new(),
        null.clone(),
    ))?;
    let r = (|| {
        let token = wait_for_server(
            &null,
            &samply_log,
            &samply_proc,
            port.clone(),
            &Nat::from_u64(30000),
        )?;
        let server_url = format!("http://127.0.0.1:{port}/{}", token.as_str());
        eprintln("Symbolicating and demangling...")?;
        let raw_json = run_proc(
            "gzip",
            vec!["-dc".to_string(), raw_profile.as_str().to_string()],
            None,
        )?;
        let profile = of_except(except(slean_lean::data::data::json_parse::parse(raw_json)))?;
        let req = build_symbolication_request(profile.clone())?;
        let (symb_req, func_maps) = (req.fst(), req.snd());
        let symb_resp = run_proc(
            "curl",
            vec![
                "--fail".to_string(),
                "-sS".to_string(),
                "--noproxy".to_string(),
                "*".to_string(),
                format!("{server_url}/symbolicate/v5"),
                "-H".to_string(),
                "Content-Type: application/json".to_string(),
                "--data-binary".to_string(),
                "@-".to_string(),
            ],
            Some(slean_lean::data::data::json::compress(symb_req.clone())),
        )?;
        let response = of_except(except(slean_lean::data::data::json_parse::parse(symb_resp)))?;
        let result = apply_symbols(profile, response, func_maps)?;
        let tmp_json = join("demangled.json");
        slean_init::system::init::system::io::write_file(
            &tmp_json,
            &slean_lean::data::data::json::compress(result),
        )?;
        run_proc(
            "gzip",
            vec![tmp_json.to_string().as_str().to_string()],
            None,
        )?;
        // Samply opens the file afresh for each request, so its existing server can serve the
        // result.
        lean_types::externs::init::system::io::rename(&join("demangled.json.gz"), &raw_path)?;
        crate::util::io::copy_file(&raw_path, &out_path)?;
        eprintln(&format!("Wrote demangled profile: {}", out.as_str()))?;
        if serve {
            eprintln(&format!("Serving on {server_url}/"))?;
            eprintln("\nOpen in Firefox Profiler:")?;
            let profile_url = format!("{server_url}/profile.json");
            let encoded =
                crate::util::url::uri_encode(&LString::new(&profile_url), LString::new(""));
            eprintln(&format!(
                "  https://profiler.firefox.com/from-url/{}",
                encoded.as_str()
            ))?;
            eprintln("\nPress Ctrl+C to stop.")?;
            let exit_code = lean_types::externs::init::system::io::child_wait(&null, &samply_proc)?;
            if exit_code != 0 {
                return user_error(&format!("samply server exited with code {exit_code}"));
            }
        }
        Ok(out.clone())
    })();
    drop(kill_safe(&null, &samply_proc));
    r
}
