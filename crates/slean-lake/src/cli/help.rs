//! Port of Lake's `Lake.CLI.Help` (`src/lake/Lake/CLI/Help.lean`): which help text a command
//! shows. The texts themselves are the original's constants, bound here as its globals, so the
//! strings returned are the very objects the compiled code returns. Lake code is not under a
//! heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LString;

lean_obj::global! {
    pub static USAGE: LString = "l_Lake_usage";
    pub static HELP_NEW: LString = "l___private_Lake_CLI_Help_0__Lake_helpNew";
    pub static HELP_INIT: LString = "l___private_Lake_CLI_Help_0__Lake_helpInit";
    pub static HELP_BUILD: LString = "l___private_Lake_CLI_Help_0__Lake_helpBuild";
    pub static HELP_CHECK_BUILD: LString = "l___private_Lake_CLI_Help_0__Lake_helpCheckBuild";
    pub static HELP_QUERY: LString = "l___private_Lake_CLI_Help_0__Lake_helpQuery";
    pub static HELP_UPDATE: LString = "l___private_Lake_CLI_Help_0__Lake_helpUpdate";
    pub static HELP_PACK: LString = "l___private_Lake_CLI_Help_0__Lake_helpPack";
    pub static HELP_UNPACK: LString = "l___private_Lake_CLI_Help_0__Lake_helpUnpack";
    pub static HELP_UPLOAD: LString = "l___private_Lake_CLI_Help_0__Lake_helpUpload";
    pub static HELP_CACHE_CLI: LString = "l___private_Lake_CLI_Help_0__Lake_helpCacheCli";
    pub static HELP_TEST: LString = "l___private_Lake_CLI_Help_0__Lake_helpTest";
    pub static HELP_CHECK_TEST: LString = "l___private_Lake_CLI_Help_0__Lake_helpCheckTest";
    pub static HELP_LINT: LString = "l___private_Lake_CLI_Help_0__Lake_helpLint";
    pub static HELP_CHECK_LINT: LString = "l___private_Lake_CLI_Help_0__Lake_helpCheckLint";
    pub static HELP_CLEAN: LString = "l___private_Lake_CLI_Help_0__Lake_helpClean";
    pub static HELP_SHAKE: LString = "l___private_Lake_CLI_Help_0__Lake_helpShake";
    pub static HELP_COMPARATOR: LString = "l___private_Lake_CLI_Help_0__Lake_helpComparator";
    pub static HELP_CHECK: LString = "l___private_Lake_CLI_Help_0__Lake_helpCheck";
    pub static HELP_SCRIPT_CLI: LString = "l___private_Lake_CLI_Help_0__Lake_helpScriptCli";
    pub static HELP_SCRIPT_LIST: LString = "l___private_Lake_CLI_Help_0__Lake_helpScriptList";
    pub static HELP_SCRIPT_RUN: LString = "l___private_Lake_CLI_Help_0__Lake_helpScriptRun";
    pub static HELP_SCRIPT_DOC: LString = "l___private_Lake_CLI_Help_0__Lake_helpScriptDoc";
    pub static HELP_SERVE: LString = "l___private_Lake_CLI_Help_0__Lake_helpServe";
    pub static HELP_ENV: LString = "l___private_Lake_CLI_Help_0__Lake_helpEnv";
    pub static HELP_EXE: LString = "l___private_Lake_CLI_Help_0__Lake_helpExe";
    pub static HELP_SAMPLY: LString = "l___private_Lake_CLI_Help_0__Lake_helpSamply";
    pub static HELP_LEAN: LString = "l___private_Lake_CLI_Help_0__Lake_helpLean";
    pub static HELP_TRANSLATE_CONFIG: LString = "l___private_Lake_CLI_Help_0__Lake_helpTranslateConfig";
    pub static HELP_CACHE_GET: LString = "l___private_Lake_CLI_Help_0__Lake_helpCacheGet";
    pub static HELP_CACHE_PUT: LString = "l___private_Lake_CLI_Help_0__Lake_helpCachePut";
    pub static HELP_CACHE_ADD: LString = "l___private_Lake_CLI_Help_0__Lake_helpCacheAdd";
    pub static HELP_CACHE_STAGE: LString = "l___private_Lake_CLI_Help_0__Lake_helpCacheStage";
    pub static HELP_CACHE_UNSTAGE: LString = "l___private_Lake_CLI_Help_0__Lake_helpCacheUnstage";
    pub static HELP_CACHE_PUT_STAGED: LString = "l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged";
    pub static HELP_CACHE_CLEAN: LString = "l___private_Lake_CLI_Help_0__Lake_helpCacheClean";
    pub static HELP_CACHE_SERVICES: LString = "l___private_Lake_CLI_Help_0__Lake_helpCacheServices";
}

/// `Lake.helpScript cmd`.
pub fn help_script(cmd: &LString) -> LString {
    match cmd.as_str() {
        "list" => &HELP_SCRIPT_LIST,
        "run" => &HELP_SCRIPT_RUN,
        "doc" => &HELP_SCRIPT_DOC,
        _ => &HELP_SCRIPT_CLI,
    }
    .get()
    .clone()
}

/// `Lake.helpCache cmd`.
pub fn help_cache(cmd: &LString) -> LString {
    match cmd.as_str() {
        "get" => &HELP_CACHE_GET,
        "put" => &HELP_CACHE_PUT,
        "add" => &HELP_CACHE_ADD,
        "stage" => &HELP_CACHE_STAGE,
        "unstage" => &HELP_CACHE_UNSTAGE,
        "put-staged" => &HELP_CACHE_PUT_STAGED,
        "clean" => &HELP_CACHE_CLEAN,
        "services" => &HELP_CACHE_SERVICES,
        _ => &HELP_CACHE_CLI,
    }
    .get()
    .clone()
}

/// `Lake.help cmd`: the command's help, else the usage.
pub fn help(cmd: &LString) -> LString {
    match cmd.as_str() {
        "new" => &HELP_NEW,
        "init" => &HELP_INIT,
        "build" => &HELP_BUILD,
        "check-build" => &HELP_CHECK_BUILD,
        "query" => &HELP_QUERY,
        "update" | "upgrade" => &HELP_UPDATE,
        "pack" => &HELP_PACK,
        "unpack" => &HELP_UNPACK,
        "upload" => &HELP_UPLOAD,
        "cache" => &HELP_CACHE_CLI,
        "test" => &HELP_TEST,
        "check-test" => &HELP_CHECK_TEST,
        "lint" => &HELP_LINT,
        "check-lint" => &HELP_CHECK_LINT,
        "clean" => &HELP_CLEAN,
        "shake" => &HELP_SHAKE,
        "comparator" => &HELP_COMPARATOR,
        "check" => &HELP_CHECK,
        "script" => &HELP_SCRIPT_CLI,
        "scripts" => &HELP_SCRIPT_LIST,
        "run" => &HELP_SCRIPT_RUN,
        "serve" => &HELP_SERVE,
        "env" => &HELP_ENV,
        "exe" | "exec" => &HELP_EXE,
        "samply" => &HELP_SAMPLY,
        "lean" => &HELP_LEAN,
        "translate-config" => &HELP_TRANSLATE_CONFIG,
        _ => &USAGE,
    }
    .get()
    .clone()
}
