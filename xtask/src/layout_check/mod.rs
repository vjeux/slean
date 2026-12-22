//! spec 036 FR12: code that builds or reads a Lean object by position, checked against this
//! version's own Lean.
pub mod facts;
pub mod read;
pub mod ty;

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let sysroot = crate::abi_gen::resolve_sysroot()?;
    let names: Vec<String> = std::fs::read_to_string(&args[1])
        .map_err(|e| e.to_string())?
        .lines()
        .map(String::from)
        .collect();
    let f = facts::Facts::read(&sysroot, &names)?;
    let text = f.render();
    let back = facts::Facts::parse(&text)?;
    assert_eq!(back.render(), text);
    std::fs::write(&args[0], text).map_err(|e| e.to_string())
}
