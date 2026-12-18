//! Port of Lean's `LeanIR` (`src/LeanIR.lean`): `leanir`, Lean's code generator as a separate
//! process. It imports one module (`import all`, with the IR of its imports), compiles the
//! declarations whose compilation `lean` postponed, saves the module's `.ir` (on top of its
//! `.ir.sig`) and writes its C code.

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::OptionApi as _;
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::{LeanEnvironment as Environment, ModuleData};
use lean_types::prelude::*;

type IoError = lean_types::init::system::io_error::Error;
type IoResult<T> = Result<T, IoError>;

fn user_error(msg: &str) -> IoError {
    slean_init::system::init::system::io_error::user_error(LString::new(msg))
}

pub(crate) fn println(s: &str) -> IoResult<()> {
    slean_init::system::init::system::io::println(
        ::lean_obj::retype(string_to_string()),
        ::lean_obj::retype(LString::new(s)),
    )
    .map(|_| ())
}

pub(crate) fn eprintln(s: &str) -> IoResult<()> {
    slean_init::system::init::system::io::eprintln(
        ::lean_obj::retype(string_to_string()),
        ::lean_obj::retype(LString::new(s)),
    )
    .map(|_| ())
}

/// `instToStringString` (`toString s = s`).
fn string_to_string() -> lean_types::init::data::to_string::basic::ToString<LString> {
    lean_types::init::data::to_string::basic::ToString::from_obj(
        INST_TO_STRING_STRING.get().clone(),
    )
}

/// `mkIRSigData env`: the exported module data, with the IR's extra constant names.
pub fn mk_ir_sig_data(env: &Environment) -> IoResult<ModuleData> {
    use lean_types::lean::environment::ModuleDataApi as _;
    let data = slean_lean::env::module_data::mk_module_data(
        env.clone(),
        lean_types::lean::environment::OLeanLevel::Exported,
        &lean_types::Option::none(),
    )?;
    let extra = slean_lean::compiler_ir::compiler::ir::compiler_m::get_ir_extra_const_names(
        env.clone(),
        lean_types::lean::environment::OLeanLevel::from_repr(OLEAN_EXPORTED),
        false,
    );
    Ok(data.with_extra_const_names(extra))
}

/// `OLeanLevel.exported` and `.private`.
const OLEAN_EXPORTED: u8 = 0;
const OLEAN_PRIVATE: u8 = 2;

/// `mkIRData env`: the header's imports with the IR's entries (`exportIREntries`, full IR for
/// `declMapExt` and `regularInitAttr`), then the private module data's other entries; no
/// constants; every IR-reachable name as an extra constant name.
pub fn mk_ir_data(env: &Environment) -> IoResult<ModuleData> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, ModuleDataApi as _};
    let ir_entries =
        slean_lean::compiler_ir::compiler::ir::compiler_m::export_ir_entries(env.clone());
    let ir_ext_names: Vec<Name> = ir_entries.iter().map(|e| e.fst().clone()).collect();
    let data = slean_lean::env::module_data::mk_module_data(
        env.clone(),
        lean_types::lean::environment::OLeanLevel::Private,
        &lean_types::Option::none(),
    )?;
    let mut entries: Vec<Prod<Name, LArray<Obj>>> = ir_entries.iter().cloned().collect();
    for e in data.entries().iter() {
        if !ir_ext_names.iter().any(|n| n == e.fst()) {
            entries.push(e.clone());
        }
    }
    let header = slean_lean::env::environment::header(env);
    let extra = slean_lean::compiler_ir::compiler::ir::compiler_m::get_ir_extra_const_names(
        env.clone(),
        lean_types::lean::environment::OLeanLevel::from_repr(OLEAN_PRIVATE),
        true,
    );
    Ok(lean_types::lean::environment::ModuleData::mk(
        header.is_module(),
        header.imports().clone(),
        LArray::from_vec(Vec::new()),
        LArray::from_vec(Vec::new()),
        extra,
        LArray::from_vec(entries),
        lean_types::Option::none(),
        lean_types::Option::none(),
    ))
}

/// `setConfigOption opts arg`: `-Dopt=val` parsed and set through the option's declaration.
pub fn set_config_option(opts: Options, arg: &str) -> IoResult<Options> {
    let Some(arg) = arg.strip_prefix("-D") else {
        return Err(user_error(&format!(
            "invalid trailing argument `{arg}`, expected argument of the form `-Dopt=val`"
        )));
    };
    let Some(pos) = arg.find('=') else {
        return Err(user_error(
            "invalid -D parameter, argument must contain '='",
        ));
    };
    let name = slean_init::core_data::init::meta::defs::string_to_name(LString::new(&arg[..pos]));
    let val = LString::new(&arg[pos + 1..]);
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let decls = lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::from_obj(
        slean_lean::data::data::options::get_option_decls()?,
    );
    match decls.get(
        |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b),
        &name,
    ) {
        Some(decl) => slean_lean::elab::language::lean::main::set_option(
            opts,
            lean_types::lean::data::options::OptionDecl::cast_ref(decl).clone(),
            name,
            val,
        ),
        None => Err(user_error(&format!(
            "unknown option '{}'",
            slean_init::core_data::init::data::to_string::name::name_to_string(name.clone(), true)
                .as_str()
        ))),
    }
}

/// `main args`: `leanir <setup.json> <output.ir> <output.c> [--stat] <-Dopt=val>...`.
pub fn main(args: Obj) -> Result<Obj, Obj> {
    run(args)
        .map(|code| Obj::boxed(code as usize))
        .map_err(Value::into_obj)
}

fn run(args: Obj) -> IoResult<u32> {
    let args: Vec<String> = lean_types::List::<LString>::from_obj(args)
        .iter()
        .map(|s| s.as_str().to_string())
        .collect();
    let [setup_file, ir_file, c_file, opt_args @ ..] = &args[..] else {
        println("usage: leanir <setup.json> <output.ir> <output.c> [--stat] <-Dopt=val>...")?;
        return Ok(1);
    };
    let setup = slean_lean::env::setup::module_setup_load(&FilePath::mk(LString::new(setup_file)))?;
    crate::leanir::import::run(setup, ir_file, c_file, opt_args)
}

lean_obj::global! {
    /// `instToStringString`.
    pub static INST_TO_STRING_STRING: Obj = "l_instToStringString";
}
