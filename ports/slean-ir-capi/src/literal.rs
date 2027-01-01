//! spec 015 FR129: the value of a constant that a tactic of an import has declared and compiled to evaluate it (`Lean.Meta.evalExpr'`: a tactic's options), where its code only builds an object from literals. Such
//! a constant is no code that has to run: what it builds is read off its code ([`slean_ir::ground`]) and given to the caller as the interpreter would give it. A file that `slean check` checks beside others then
//! stays where it is (spec 044 FR62), where it left as soon as it evaluated something of its own.
//!
//! What's asked for that is the object, against the type for which the caller takes it. The kernel has checked that the constant has this type, and the code that the compiler made of it can still build something else:
//! by an axiom, a `sorry`, an unsafe cast or an `@[implemented_by]`. Code that runs with such an object reads and writes where it likes, in a process that others are in. So each part has to have the form that its type
//! says ([`Fits`]): as a Lean program makes it, from the layouts that the compiler recorded as it compiled the types. Anything else goes on as before. (proofs/LiteralConstants.lean)

use super::*;
use lean_types::derive::BEq as _;
use lean_types::lean::compiler::lcnf::basic::CtorInfoApi as _;
use lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfo;
use lean_types::lean::compiler::lcnf::to_impure_type::{
    CtorFieldInfoView, CtorLayout, CtorLayoutApi as _,
};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::expr::{Expr, ExprView};
use slean_ir::ground::{self, Grounds, Object, Value as Ground};
use slean_lean::compiler::lcnf::impure::to_impure_type::IMPURE_TRIVIAL_STRUCTURE_INFO_EXT as IS_ITS_FIELD;
use slean_lean::lean_globals::lean::compiler::lcnf::to_impure_type::CTOR_LAYOUT_EXT;
use slean_leanobj::instantiate::instantiate1;
use slean_leanobj::obj::ExprExt as _;

/// The constant `c` of the environment `env` (`Name`), for a caller who takes its value for one of type `ty` (`Expr`): `some` with the value, where its code builds it from literals and it's one that `ty` has; else
/// `none`, and [`lean_eval_const`] says what it is.
///
/// # Safety
/// Called with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_literal_const(env: Obj, opts: Obj, c: Obj, ty: Obj) -> Obj {
    init();
    let (c, ty) = (c as RawLean, ty as RawLean);
    // SAFETY: the caller's contract.
    let (env, c, ty) = unsafe {
        let c = lean_obj::ffi::borrow::<LObj>(&c);
        let ty = lean_obj::ffi::borrow::<Expr>(&ty);
        (LeanEnv::new(env, opts), name_of(name_id(c)), ty)
    };
    let value = env.literal(&c, ty);
    let value = abi::without_heartbeats(|| lean_types::Option::<LObj>::from_option(value));
    into_raw(value.into_obj()) as Obj
}

/// The file's own constants, as [`Grounds`] asks for them.
struct OwnConstants<'a, O: Objects>(&'a LeanEnv<O>);

impl<O: Objects> ground::Code for OwnConstants<'_, O> {
    fn constant(&mut self, c: &Name) -> Option<Arc<slean_ir::types::Decl>> {
        let env = self.0;
        if !env.is_the_files(c) || env.imported_module(c).is_some() || env.has_init_attr(c) {
            return None;
        }
        let d = env.find_decl_at(intern(c), false, None)?;
        if asked::on() {
            gives_what_it_names(d.as_obj());
        }
        let decl = Decoder::new().decl(LiveObj(raw(&d)), None).ok()?;
        // (one that has a `sorry` behind it isn't evaluated: `run_boxed` says so)
        let has_sorry =
            matches!(&decl, slean_ir::types::Decl::Fdecl { info, .. } if info.sorry_dep.is_some());
        (!has_sorry).then(|| Arc::new(decl))
    }
    // (no function, no array and no name is among what's given)
    fn closes(&mut self, _: &Name) -> bool {
        false
    }
    fn is_leans(&mut self, _: &Name) -> bool {
        false
    }
}

impl<O: Objects> LeanEnv<O> {
    /// [`slean_literal_const`].
    fn literal(&self, c: &Name, ty: &Expr) -> Option<LObj> {
        // In a file with `module` a name can stand for another type than in the code of an import, which has types that the file doesn't see. And the profiler says how long an evaluation takes.
        let is_module = self.env().base().private().header().is_module();
        if is_module || slean_lean::data::util::profile::is_on(self.opts()) {
            return None;
        }
        is_given(c);
        let mut grounds = Grounds::default();
        let value = abi::without_heartbeats(|| {
            let value = grounds.of(c, &mut OwnConstants(self))?.value;
            let mut fits = Fits {
                env: self.env(),
                objects: &grounds.objects,
                met: vec![Vec::new(); grounds.objects.len()],
                todo: vec![(value, ty.clone())],
            };
            fits.all().map(|()| value)
        })?;
        made(value, &grounds.objects)
    }
}

/// What's still to be asked, of a constant's value and of what's in it: whether each is one that its type has.
struct Fits<'a> {
    env: &'a LeanEnvironment,
    objects: &'a [(Name, Object)],
    /// The types that each object was asked for. (One object can be in many places.)
    met: Vec<Vec<Expr>>,
    /// (Not by recursion: a list's literal is as deep as it's long.)
    todo: Vec<(Ground, Expr)>,
}

/// A field that has a place in its constructor's object: its type, and that place.
struct Field {
    ty: Expr,
    at: At,
}

enum At {
    Object(usize),
    /// So many bytes, from this one on behind the object fields.
    Scalar {
        bytes: usize,
        from: usize,
    },
}

/// What the values of a type are as a program runs.
enum Is {
    Number,
    Text,
    /// Numbers of so many bytes.
    Word(usize),
    /// What these constructors make of any values of their fields' types, with these parameters of the type.
    Made(Vec<LName>, Vec<Expr>),
}

impl Fits<'_> {
    fn all(&mut self) -> Option<()> {
        while let Some((value, ty)) = self.todo.pop() {
            if let Ground::Object(o) = value {
                if self.met[o].iter().any(|t| t.beq(&ty)) {
                    continue;
                }
                self.met[o].push(ty.clone());
            }
            self.one(value, ty)?;
        }
        Some(())
    }

    /// Whether `value`, an object or a boxed number, is one of type `ty`: what an object has in its fields is still to be asked.
    fn one(&mut self, value: Ground, ty: Expr) -> Option<()> {
        let (ctors, params) = match (self.is(ty)?, value) {
            (Is::Number, Ground::Tagged(_)) => return Some(()),
            (Is::Text, Ground::Object(o)) => {
                return matches!(self.objects[o].1, Object::Str(_)).then_some(());
            }
            (Is::Word(bytes @ 1..=4), Ground::Tagged(n)) => {
                return (n >> (8 * bytes) == 0).then_some(());
            }
            (Is::Made(ctors, params), _) => (ctors, params),
            _ => return None,
        };
        let (tag, fields, scalars): (_, &[Ground], &[u8]) = match value {
            Ground::Tagged(n) => (n, &[], &[]),
            Ground::Object(o) => match &self.objects[o].1 {
                Object::Ctor {
                    tag,
                    fields,
                    scalars,
                } if !fields.is_empty() || !scalars.is_empty() => {
                    (u64::from(*tag), fields, scalars)
                }
                _ => return None,
            },
        };
        let ctor = ctors.get(usize::try_from(tag).ok()?)?;
        let (declared, size) = self.fields(ctor, &params)?;
        if size != (fields.len(), scalars.len()) {
            return None;
        }
        for Field { ty, at } in declared {
            match at {
                At::Object(i) => self.todo.push((*fields.get(i)?, ty)),
                At::Scalar { bytes, from } => {
                    let mut n = [0; 8];
                    n[..bytes].copy_from_slice(scalars.get(from..from + bytes)?);
                    self.scalar(u64::from_le_bytes(n), bytes, ty)?;
                }
            }
        }
        Some(())
    }

    /// Whether the number `n`, of so many bytes, is a value of type `ty`: one of the same bytes, or a constructor without fields.
    fn scalar(&self, n: u64, bytes: usize, ty: Expr) -> Option<()> {
        match self.is(ty)? {
            Is::Word(its) => (its == bytes).then_some(()),
            Is::Made(ctors, params) => {
                let ctor = ctors.get(usize::try_from(n).ok()?)?;
                self.fields(ctor, &params)?.0.is_empty().then_some(())
            }
            Is::Number | Is::Text => None,
        }
    }

    /// What the values of the type `ty` are. `None` where they're more than what their constructors make: of a type of the runtime's own but these, of one that's unsafe or has indices, and of one whose constructors
    /// or cases are other code or a C function (`@[implemented_by]`, as with a computed field, `@[extern]`, `@[csimp]`).
    fn is(&self, mut ty: Expr) -> Option<Is> {
        use lean_types::lean::declaration::InductiveValApi as _;
        use slean_lean::compiler::lcnf::util::is_runtime_builtin_type;
        use slean_lean::compiler_ir::compiler::{
            c_simp_attr::is_replaced, extern_attr::is_extern,
            implemented_by_attr::get_implemented_by_q,
        };
        loop {
            let mut params = Vec::new();
            let mut head = &ty;
            while let ExprView::App { r#fn, arg } = head.view() {
                params.push(arg.clone());
                head = r#fn;
            }
            params.reverse();
            let ExprView::Const { decl_name, .. } = head.view() else {
                return None;
            };
            if is_runtime_builtin_type(decl_name) {
                return Some(match str_bytes(decl_name.as_obj().ctor()?.field(1)) {
                    b"Nat" => Is::Number,
                    b"String" => Is::Text,
                    b"UInt8" => Is::Word(1),
                    b"UInt16" => Is::Word(2),
                    b"UInt32" => Is::Word(4),
                    b"UInt64" => Is::Word(8),
                    _ => return None,
                });
            }
            let info = self.imported(decl_name)?;
            let ConstantInfoView::InductInfo { val } = info.view() else {
                return None;
            };
            let is_plain = !val.is_unsafe()
                && val.num_indices().to_small() == Some(0)
                && val.num_params().to_small() == Some(params.len());
            let ctors: Vec<LName> = val.ctors().iter().cloned().collect();
            let cases = lean_types::names::with(decl_name.clone(), Part::Str("casesOn"));
            let is_other_code = |n: &LName| {
                let by = get_implemented_by_q(self.env.clone(), n.clone());
                by.get().is_some()
                    || is_extern(self.env.clone(), n.clone())
                    || is_replaced(self.env, n)
            };
            if !is_plain || ctors.iter().chain([&cases]).any(is_other_code) {
                return None;
            }
            let its: lean_types::Option<TrivialStructureInfo> =
                self.recorded(IS_ITS_FIELD.get(), decl_name)?;
            if its.get().is_none() {
                return Some(Is::Made(ctors, params));
            }
            // (one field that counts: the values are that field's)
            let [field] = &self.field_types(ctors.first()?, &params)?[..] else {
                return None;
            };
            ty = field.clone();
        }
    }

    /// The fields of the constructor `ctor` of a type with these parameters, by its recorded layout, and how many object fields and bytes behind them its object has. `None` if one isn't there as the program runs, a
    /// proof or a type, as a value is more than its shape then; or if one lies elsewhere.
    fn fields(&self, ctor: &LName, params: &[Expr]) -> Option<(Vec<Field>, (usize, usize))> {
        let types = self.field_types(ctor, params)?;
        let layout: CtorLayout = self.recorded(CTOR_LAYOUT_EXT.get().as_obj(), ctor)?;
        let (info, places) = (layout.ctor_info(), layout.field_info());
        let [objects, words, bytes] =
            [info.size(), info.usize(), info.ssize()].map(|n| n.to_small());
        if words? != 0 || places.len() != types.len() {
            return None;
        }
        let mut before = 0;
        let mut at = |place: &lean_types::lean::compiler::lcnf::to_impure_type::CtorFieldInfo| {
            Some(match place.view() {
                // (one behind the other, so that each of the object's has a type)
                CtorFieldInfoView::Object { i, .. } => {
                    let i = i.to_small().filter(|i| *i == before)?;
                    before += 1;
                    At::Object(i)
                }
                CtorFieldInfoView::Scalar { sz, offset, .. } => At::Scalar {
                    bytes: sz.to_small().filter(|sz| *sz <= 8)?,
                    from: offset.to_small()?,
                },
                _ => return None,
            })
        };
        let fields = types.into_iter().zip(places.iter());
        let fields = fields.map(|(ty, place)| Some(Field { ty, at: at(place)? }));
        let fields = fields.collect::<Option<_>>()?;
        let size = (objects?, bytes?.next_multiple_of(8));
        (before == size.0).then_some((fields, size))
    }

    /// The types of the constructor's fields. `None` if one goes by an earlier field's value.
    fn field_types(&self, ctor: &LName, params: &[Expr]) -> Option<Vec<Expr>> {
        use lean_types::lean::declaration::{ConstantValApi as _, ConstructorValApi as _};
        let info = self.imported(ctor)?;
        let ConstantInfoView::CtorInfo { val } = info.view() else {
            return None;
        };
        let mut ty = val.to_constant_val().r#type().clone();
        for param in params {
            let ExprView::ForallE { body, .. } = ty.view() else {
                return None;
            };
            ty = instantiate1(body, param);
        }
        let mut all = Vec::new();
        while let ExprView::ForallE {
            binder_type, body, ..
        } = ty.view()
        {
            if binder_type.has_loose_bvars() {
                return None;
            }
            all.push(binder_type.clone());
            ty = body.clone();
        }
        Some(all)
    }

    /// What the compiler recorded in the table `ext` of the import's type or constructor `n`, as it compiled that (`compileInductives`).
    fn recorded<T: Value>(&self, ext: &LObj, n: &LName) -> Option<T> {
        use slean_lean::env::env_extension::map_find_with;
        let ext = MapDeclarationExtension::<LObj>::cast_ref(ext);
        let mode = ext
            .to_persistent_env_extension()
            .to_env_extension()
            .async_mode();
        let level = lean_types::lean::environment::OLeanLevel::Exported;
        let found = |its: Option<&LObj>| its.cloned().map(T::from_obj);
        map_find_with(ext, self.env, n, mode, level, found)
    }

    fn imported(&self, n: &LName) -> Option<lean_types::lean::declaration::ConstantInfo> {
        use slean_lean::env::environment::{find, is_imported_const};
        is_imported_const(self.env, n).then(|| find(self.env, n, false))?
    }
}

/// The object that `value` is. (In heartbeats it costs what the interpreter takes for it: each constructor's object is one, and a text none, spec 015 FR2.)
fn made(value: Ground, objects: &[(Name, Object)]) -> Option<LObj> {
    let of = |v: &Ground, all: &[LObj]| match v {
        Ground::Tagged(n) => LObj::boxed(*n as usize),
        Ground::Object(o) => all[*o].clone(),
    };
    // (each refers only to those before it)
    let mut all: Vec<LObj> = Vec::with_capacity(objects.len());
    for (_, object) in objects {
        all.push(match object {
            Object::Str(s) => abi::without_heartbeats(|| LString::new(s).into_obj()),
            Object::Ctor {
                tag,
                fields,
                scalars,
            } => {
                let fields: Vec<LObj> = fields.iter().map(|v| of(v, &all)).collect();
                LObj::new_ctor_from(*tag, fields, scalars)
            }
            Object::Closure { .. } | Object::Array(_) | Object::Bytes(_) => return None,
        });
    }
    Some(of(&value, &all))
}
