import Lean
open Lean

/-!
The closed constants slean-env builds in Rust as global ports (spec 002 FR16): the autoParam
syntax of `:= by …` defaults, named constants and the instances' values, printed so the oracle
compares them with the reference's.
-/

#eval Lean.AttributeImplCore.ref._autoParam
#eval Lean.registerEnumAttributes._auto_1
#eval Lean.registerTagAttribute._auto_1
#eval Lean.Core.Context.optionFlags_eq._autoParam
#eval Lean.Core.mkSnapshot?._auto_1
#eval Lean.Core.wrapAsyncAsSnapshot._auto_1
#eval Lean.SimplePersistentEnvExtensionDescr.name._autoParam
#eval Lean.mkMapDeclarationExtension._auto_3
#eval Lean.mkTagDeclarationExtension._auto_1
#eval Lean.PersistentEnvExtensionDescrCore.name._autoParam
#eval Lean.registerEnvExtension._auto_1
#eval Lean.KeyedDeclsAttribute.init._auto_1
#eval Lean.ScopedEnvExtension.Descr.name._autoParam
#eval Lean.SimpleScopedEnvExtension.Descr.name._autoParam
#eval Lean.unknownIdentifierMessageTag
#eval show MetaM Unit from do logInfo Lean.useDiagnosticMsg
#eval (default : Lean.AttributeKind)
#eval (default : Lean.AttributeApplicationTime)
#eval (default : Lean.ConstantKind)
#eval (default : Lean.Kernel.Diagnostics).enabled
#eval (default : Lean.DeclNameGenerator).namePrefix
#eval (default : Lean.DeclNameGenerator).idx
#eval (default : Lean.ModuleData).imports.size
#eval (default : Lean.EffectiveImport).toImport.module
#eval (default : Lean.DeprecatedModuleEntry).message?
#eval (default : Lean.KeyedDeclsAttribute.OLeanEntry).key
#eval (default : Lean.KeyedDeclsAttribute.OLeanEntry).declName
#eval (default : Lean.AttributeImplCore).name
#eval (default : Lean.AttributeImplCore).ref
#eval (default : Lean.AttributeImplCore).descr
#eval (default : Lean.AttributeImplCore).applicationTime
#eval (default : Lean.AttributeImpl).name
#eval (default : Lean.TagAttribute).attr.name
#eval toString (default : Lean.ModuleIdx)
#eval (Lean.AttributeKind.global == Lean.AttributeKind.local, toString Lean.AttributeKind.scoped)
#eval (Lean.OLeanLevel.exported, compare Lean.OLeanLevel.exported Lean.OLeanLevel.private)
#eval (Lean.ConstantKind.defn, Lean.ConstantKind.defn == Lean.ConstantKind.thm)
#eval (default : Lean.AsyncConstantInfo).name
#eval (default : Lean.AsyncConstantInfo).kind
