//! The entry points of `Lean.Meta.SynthInstance` (`src/Lean/Meta/SynthInstance.lean`): the ported
//! ones (see `synth_instance.rs`) and forwarders to the compiled module for the others.

use slean_leanobj::port;
use slean_leanobj::statics::SyncPtr;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.SynthInstance";

type O = *mut lean_object;

// `lean_synth_pending` is the export name of `synthPendingImp`.
slean_leanobj::forward! {
    fn lean_synth_pending(a0: O, a1: O, a2: O, a3: O, a4: O) -> O; // _private.Lean.Meta.SynthInstance.0.Lean.Meta.synthPendingImp (export)
    fn l_Lean_Meta_SynthInstance_MkTableKey_normExpr(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.MkTableKey.normExpr def (Object, Object) : Object
    fn l_Lean_Meta_SynthInstance_MkTableKey_normLevel(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.MkTableKey.normLevel def (TObject, Object) : Object
    fn l_Lean_Meta_SynthInstance_Waiter_consumerNode_elim(a0: O, a1: O, a2: O, a3: O) -> O; // Lean.Meta.SynthInstance.Waiter.consumerNode.elim def (Erased, TObject, Erased, TObject) : TObject
    fn l_Lean_Meta_SynthInstance_Waiter_consumerNode_elim___redArg(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.Waiter.consumerNode.elim._redArg def (TObject, TObject) : TObject
    fn l_Lean_Meta_SynthInstance_Waiter_ctorElim(a0: O, a1: O, a2: O, a3: O, a4: O) -> O; // Lean.Meta.SynthInstance.Waiter.ctorElim def (Erased, @& TObject, TObject, Erased, TObject) : TObject
    fn l_Lean_Meta_SynthInstance_Waiter_ctorElim___boxed(a0: O, a1: O, a2: O, a3: O, a4: O) -> O; // Lean.Meta.SynthInstance.Waiter.ctorElim (boxed)
    fn l_Lean_Meta_SynthInstance_Waiter_ctorElim___redArg(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.Waiter.ctorElim._redArg def (TObject, TObject) : TObject
    fn l_Lean_Meta_SynthInstance_Waiter_isRoot(a0: O) -> u8; // Lean.Meta.SynthInstance.Waiter.isRoot def (@& TObject) : UInt8
    fn l_Lean_Meta_SynthInstance_Waiter_isRoot___boxed(a0: O) -> O; // Lean.Meta.SynthInstance.Waiter.isRoot (boxed)
    fn l_Lean_Meta_SynthInstance_Waiter_root_elim(a0: O, a1: O, a2: O, a3: O) -> O; // Lean.Meta.SynthInstance.Waiter.root.elim def (Erased, TObject, Erased, TObject) : TObject
    fn l_Lean_Meta_SynthInstance_Waiter_root_elim___redArg(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.Waiter.root.elim._redArg def (TObject, TObject) : TObject
    fn l_Lean_Meta_SynthInstance_addAnswer(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.addAnswer def (Object, @& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_addAnswer___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O) -> O; // Lean.Meta.SynthInstance.addAnswer (boxed)
    fn l_Lean_Meta_SynthInstance_checkSystem(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.checkSystem def (@& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_checkSystem___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.checkSystem (boxed)
    fn l_Lean_Meta_SynthInstance_checkSystem___redArg(a0: O, a1: O, a2: O) -> O; // Lean.Meta.SynthInstance.checkSystem._redArg def (@& Object, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_checkSystem___redArg___boxed(a0: O, a1: O, a2: O, a3: O) -> O; // Lean.Meta.SynthInstance.checkSystem._redArg (boxed)
    fn l_Lean_Meta_SynthInstance_consume(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.consume def (Object, @& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_consume___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O) -> O; // Lean.Meta.SynthInstance.consume (boxed)
    fn l_Lean_Meta_SynthInstance_findEntry_x3f(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.findEntry? def (@& Object, @& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_findEntry_x3f___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O) -> O; // Lean.Meta.SynthInstance.findEntry? (boxed)
    fn l_Lean_Meta_SynthInstance_findEntry_x3f___redArg(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.findEntry?._redArg def (@& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_findEntry_x3f___redArg___boxed(a0: O, a1: O, a2: O) -> O; // Lean.Meta.SynthInstance.findEntry?._redArg (boxed)
    fn l_Lean_Meta_SynthInstance_generate(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.generate def (@& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_generate___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.generate (boxed)
    fn l_Lean_Meta_SynthInstance_getEntry(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.getEntry def (@& Object, @& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_getEntry___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O) -> O; // Lean.Meta.SynthInstance.getEntry (boxed)
    fn l_Lean_Meta_SynthInstance_getInstances(a0: O, a1: O, a2: O, a3: O, a4: O) -> O; // Lean.Meta.SynthInstance.getInstances def (Object, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_getInstances___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.getInstances (boxed)
    fn l_Lean_Meta_SynthInstance_getMaxHeartbeats(a0: O) -> O; // Lean.Meta.SynthInstance.getMaxHeartbeats def (@& Object) : TObject
    fn l_Lean_Meta_SynthInstance_getMaxHeartbeats___boxed(a0: O) -> O; // Lean.Meta.SynthInstance.getMaxHeartbeats (boxed)
    fn l_Lean_Meta_SynthInstance_getNextToResume(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.getNextToResume def (@& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_getNextToResume___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.getNextToResume (boxed)
    fn l_Lean_Meta_SynthInstance_getNextToResume___redArg(a0: O) -> O; // Lean.Meta.SynthInstance.getNextToResume._redArg def (@& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_getNextToResume___redArg___boxed(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.getNextToResume._redArg (boxed)
    fn l_Lean_Meta_SynthInstance_getResult(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.getResult def (@& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_getResult___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.getResult (boxed)
    fn l_Lean_Meta_SynthInstance_getResult___redArg(a0: O) -> O; // Lean.Meta.SynthInstance.getResult._redArg def (@& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_getResult___redArg___boxed(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.getResult._redArg (boxed)
    fn l_Lean_Meta_SynthInstance_getSubgoals(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O) -> O; // Lean.Meta.SynthInstance.getSubgoals def (Object, Object, @& Object, Object, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_getSubgoals___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O, a8: O) -> O; // Lean.Meta.SynthInstance.getSubgoals (boxed)
    fn l_Lean_Meta_SynthInstance_getTop(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.getTop def (@& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_getTop___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.getTop (boxed)
    fn l_Lean_Meta_SynthInstance_getTop___redArg(a0: O) -> O; // Lean.Meta.SynthInstance.getTop._redArg def (@& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_getTop___redArg___boxed(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.getTop._redArg (boxed)
    fn l_Lean_Meta_SynthInstance_instInhabitedSynthM(a0: O) -> O; // Lean.Meta.SynthInstance.instInhabitedSynthM def (Erased) : Object
    fn l_Lean_Meta_SynthInstance_instInhabitedSynthM___redArg() -> O; // Lean.Meta.SynthInstance.instInhabitedSynthM._redArg def (Void) : Object
    fn l_Lean_Meta_SynthInstance_instInhabitedSynthM___redArg___boxed(a0: O) -> O; // Lean.Meta.SynthInstance.instInhabitedSynthM._redArg (boxed)
    fn l_Lean_Meta_SynthInstance_isNewAnswer(a0: O, a1: O) -> u8; // Lean.Meta.SynthInstance.isNewAnswer def (@& Object, @& Object) : UInt8
    fn l_Lean_Meta_SynthInstance_isNewAnswer___boxed(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.isNewAnswer (boxed)
    fn l_Lean_Meta_SynthInstance_main(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.main def (Object, TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_main___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.main (boxed)
    fn l_Lean_Meta_SynthInstance_mkGeneratorNode_x3f(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.mkGeneratorNode? def (Object, Object, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_mkGeneratorNode_x3f___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.mkGeneratorNode? (boxed)
    fn l_Lean_Meta_SynthInstance_mkTableKey(a0: O, a1: O, a2: O, a3: O) -> O; // Lean.Meta.SynthInstance.mkTableKey def (Erased, Object, Object, Object) : TObject
    fn l_Lean_Meta_SynthInstance_mkTableKeyFor(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O) -> O; // Lean.Meta.SynthInstance.mkTableKeyFor def (Object, Object, @& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_mkTableKeyFor___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O, a8: O) -> O; // Lean.Meta.SynthInstance.mkTableKeyFor (boxed)
    fn l_Lean_Meta_SynthInstance_mkTableKey___redArg(a0: O, a1: O, a2: O) -> O; // Lean.Meta.SynthInstance.mkTableKey._redArg def (Object, Object, Object) : TObject
    fn l_Lean_Meta_SynthInstance_modifyTop(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.modifyTop def (Object, @& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_modifyTop___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O) -> O; // Lean.Meta.SynthInstance.modifyTop (boxed)
    fn l_Lean_Meta_SynthInstance_modifyTop___redArg(a0: O, a1: O) -> O; // Lean.Meta.SynthInstance.modifyTop._redArg def (Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_modifyTop___redArg___boxed(a0: O, a1: O, a2: O) -> O; // Lean.Meta.SynthInstance.modifyTop._redArg (boxed)
    fn l_Lean_Meta_SynthInstance_newSubgoal(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O, a8: O, a9: O) -> O; // Lean.Meta.SynthInstance.newSubgoal def (Object, Object, Object, TObject, @& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_newSubgoal___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O, a8: O, a9: O, a10: O) -> O; // Lean.Meta.SynthInstance.newSubgoal (boxed)
    fn l_Lean_Meta_SynthInstance_resume(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.resume def (@& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_resume___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.resume (boxed)
    fn l_Lean_Meta_SynthInstance_step(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.step def (@& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_step___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.step (boxed)
    fn l_Lean_Meta_SynthInstance_synth(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.synth def (@& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_synth___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.synth (boxed)
    fn l_Lean_Meta_SynthInstance_tryAnswer(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O, a8: O) -> O; // Lean.Meta.SynthInstance.tryAnswer def (Object, Object, Object, @& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_tryAnswer___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O, a8: O, a9: O) -> O; // Lean.Meta.SynthInstance.tryAnswer (boxed)
    fn l_Lean_Meta_SynthInstance_tryResolve(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O; // Lean.Meta.SynthInstance.tryResolve def (Object, Object, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_tryResolve___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O; // Lean.Meta.SynthInstance.tryResolve (boxed)
    fn l_Lean_Meta_SynthInstance_wakeUp(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O) -> O; // Lean.Meta.SynthInstance.wakeUp def (Object, TObject, @& Object, @& TObject, @& Object, @& TObject, @& Object, @& TObject, Void) : Object
    fn l_Lean_Meta_SynthInstance_wakeUp___boxed(a0: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O, a8: O) -> O; // Lean.Meta.SynthInstance.wakeUp (boxed)
}

#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_SynthInstance_MkTableKey_instMonadMCtxM: SyncPtr = SyncPtr::boxed(0);
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_SynthInstance_instInhabitedAnswer: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_SynthInstance_instInhabitedAnswer_default: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_SynthInstance_instInhabitedConsumerNode: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_SynthInstance_instInhabitedConsumerNode_default: O =
    std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode_default: O =
    std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_SynthInstance_instInhabitedInstance: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_SynthInstance_instInhabitedInstance_default: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_backward_synthInstance_canonInstances: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_debug_synthInstance_checkCacheHits: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_synthInstance_maxHeartbeats: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_synthInstance_maxSize: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_trace_Meta_synthInstance: O = std::ptr::null_mut();

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_SynthInstance, meta_initialize_Lean_Meta_SynthInstance, initialize_Lean_Meta_SynthInstance;
    imports: [
        Init_Data_Array_InsertionSort: runtime_initialize_Init_Data_Array_InsertionSort, initialize_Init_Data_Array_InsertionSort,
        Init_While: runtime_initialize_Init_While, initialize_Init_While,
        Lean_Meta_AbstractMVars: runtime_initialize_Lean_Meta_AbstractMVars, initialize_Lean_Meta_AbstractMVars,
        Lean_Meta_Check: runtime_initialize_Lean_Meta_Check, initialize_Lean_Meta_Check,
        Lean_Meta_Instances: runtime_initialize_Lean_Meta_Instances, initialize_Lean_Meta_Instances,
        Lean_Util_CollectFVars: runtime_initialize_Lean_Util_CollectFVars, initialize_Lean_Util_CollectFVars,
    ];
    globals: [l_Lean_Meta_SynthInstance_instInhabitedAnswer, l_Lean_Meta_SynthInstance_instInhabitedAnswer_default, l_Lean_Meta_SynthInstance_instInhabitedConsumerNode, l_Lean_Meta_SynthInstance_instInhabitedConsumerNode_default, l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode, l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode_default, l_Lean_Meta_SynthInstance_instInhabitedInstance, l_Lean_Meta_SynthInstance_instInhabitedInstance_default, l_Lean_Meta_backward_synthInstance_canonInstances, l_Lean_Meta_debug_synthInstance_checkCacheHits, l_Lean_Meta_synthInstance_maxHeartbeats, l_Lean_Meta_synthInstance_maxSize, l_Lean_Meta_trace_Meta_synthInstance];
    aliases: [l_Lean_Meta_SynthInstance_MkTableKey_instMonadMCtxM];
    runtime: |builtin| unsafe {
        type Init = unsafe extern "C" fn(u8) -> O;
        let res = port::original::<Init>("runtime_initialize_Lean_Meta_SynthInstance")(builtin);
        if lean_io_result_is_error(res) {
            return Some(res);
        }
        lean_dec_ref(res);
            l_Lean_Meta_SynthInstance_instInhabitedAnswer = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedAnswer");
            l_Lean_Meta_SynthInstance_instInhabitedAnswer_default = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedAnswer_default");
            l_Lean_Meta_SynthInstance_instInhabitedConsumerNode = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedConsumerNode");
            l_Lean_Meta_SynthInstance_instInhabitedConsumerNode_default = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedConsumerNode_default");
            l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode");
            l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode_default = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode_default");
            l_Lean_Meta_SynthInstance_instInhabitedInstance = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedInstance");
            l_Lean_Meta_SynthInstance_instInhabitedInstance_default = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedInstance_default");
            l_Lean_Meta_backward_synthInstance_canonInstances = port::original_global("l_Lean_Meta_backward_synthInstance_canonInstances");
            l_Lean_Meta_debug_synthInstance_checkCacheHits = port::original_global("l_Lean_Meta_debug_synthInstance_checkCacheHits");
            l_Lean_Meta_synthInstance_maxHeartbeats = port::original_global("l_Lean_Meta_synthInstance_maxHeartbeats");
            l_Lean_Meta_synthInstance_maxSize = port::original_global("l_Lean_Meta_synthInstance_maxSize");
            l_Lean_Meta_trace_Meta_synthInstance = port::original_global("l_Lean_Meta_trace_Meta_synthInstance");
        None
    };
    meta: |builtin| unsafe {
        type Init = unsafe extern "C" fn(u8) -> O;
        let res = port::original::<Init>("meta_initialize_Lean_Meta_SynthInstance")(builtin);
        if lean_io_result_is_error(res) {
            return Some(res);
        }
        lean_dec_ref(res);
            l_Lean_Meta_SynthInstance_instInhabitedAnswer = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedAnswer");
            l_Lean_Meta_SynthInstance_instInhabitedAnswer_default = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedAnswer_default");
            l_Lean_Meta_SynthInstance_instInhabitedConsumerNode = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedConsumerNode");
            l_Lean_Meta_SynthInstance_instInhabitedConsumerNode_default = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedConsumerNode_default");
            l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode");
            l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode_default = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode_default");
            l_Lean_Meta_SynthInstance_instInhabitedInstance = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedInstance");
            l_Lean_Meta_SynthInstance_instInhabitedInstance_default = port::original_global("l_Lean_Meta_SynthInstance_instInhabitedInstance_default");
            l_Lean_Meta_backward_synthInstance_canonInstances = port::original_global("l_Lean_Meta_backward_synthInstance_canonInstances");
            l_Lean_Meta_debug_synthInstance_checkCacheHits = port::original_global("l_Lean_Meta_debug_synthInstance_checkCacheHits");
            l_Lean_Meta_synthInstance_maxHeartbeats = port::original_global("l_Lean_Meta_synthInstance_maxHeartbeats");
            l_Lean_Meta_synthInstance_maxSize = port::original_global("l_Lean_Meta_synthInstance_maxSize");
            l_Lean_Meta_trace_Meta_synthInstance = port::original_global("l_Lean_Meta_trace_Meta_synthInstance");
        None
    };
}

/// Every entry point of the port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = forwarders();
    v.extend(ported());
    v.extend([
        &raw const l_Lean_Meta_SynthInstance_MkTableKey_instMonadMCtxM as *const (),
        &raw const l_Lean_Meta_SynthInstance_instInhabitedAnswer as *const (),
        &raw const l_Lean_Meta_SynthInstance_instInhabitedAnswer_default as *const (),
        &raw const l_Lean_Meta_SynthInstance_instInhabitedConsumerNode as *const (),
        &raw const l_Lean_Meta_SynthInstance_instInhabitedConsumerNode_default as *const (),
        &raw const l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode as *const (),
        &raw const l_Lean_Meta_SynthInstance_instInhabitedGeneratorNode_default as *const (),
        &raw const l_Lean_Meta_SynthInstance_instInhabitedInstance as *const (),
        &raw const l_Lean_Meta_SynthInstance_instInhabitedInstance_default as *const (),
        &raw const l_Lean_Meta_backward_synthInstance_canonInstances as *const (),
        &raw const l_Lean_Meta_debug_synthInstance_checkCacheHits as *const (),
        &raw const l_Lean_Meta_synthInstance_maxHeartbeats as *const (),
        &raw const l_Lean_Meta_synthInstance_maxSize as *const (),
        &raw const l_Lean_Meta_trace_Meta_synthInstance as *const (),
        runtime_initialize_Lean_Meta_SynthInstance as *const (),
        meta_initialize_Lean_Meta_SynthInstance as *const (),
        initialize_Lean_Meta_SynthInstance as *const (),
    ]);
    v
}

// ---------------------------------------------------------------------------------------------
// Ported entry points.

use crate::basic::MetaM;
use crate::synth_instance as si;
use slean_core::core_m::into_result;
use slean_core::views::{Expr, Obj, own};

/// `maxResultSize? : Option Nat` (owned).
fn max_result_size(o: O) -> Option<usize> {
    let o: Obj = unsafe { own(o) };
    if o.is_scalar() {
        None
    } else {
        Some(unsafe { o.field::<Obj>(0) }.unbox())
    }
}

/// Defines a `MetaM` entry point: its own arguments, then the four context arguments
/// (borrowed); `owned` are the arguments it consumes. Checked against the original under
/// `SLEAN_RUST_CHECK`.
macro_rules! meta_fn {
    ($name:literal, fn $sym:ident($($a:ident),*), owned [$($o:ident),*], |$m:ident| $body:expr) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $sym($($a: O,)* ctx: O, st: O, cctx: O, cst: O) -> O {
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($(meta_fn!(@o $a),)* O, O, O, O) -> O;
            let lean = move || unsafe { port::original_cached::<F>(&ORIGINAL, stringify!($sym))($($a,)* ctx, st, cctx, cst) };
            if !port::enabled(MODULE) {
                return lean();
            }
            let rust = move || {
                let $m = unsafe { MetaM::new(ctx, st, cctx, cst) };
                into_result($body)
            };
            unsafe { slean_leanobj::crosscheck_m::monadic(MODULE, $name, &[st, cst], &[$($o),*], rust, lean) }
        }
    };
    (@o $a:ident) => { O };
}

/// The `___boxed` form of a `MetaM` entry point whose own arguments are all owned: the
/// context arguments owned too, then the erased world.
macro_rules! meta_boxed {
    ($($boxed:ident => $f:ident($($a:ident),*);)*) => {$(
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($($a: O,)* ctx: O, st: O, cctx: O, cst: O, _w: O) -> O {
            let r = unsafe { $f($($a,)* ctx, st, cctx, cst) };
            for o in [ctx, st, cctx, cst] {
                unsafe { lean_dec(o) };
            }
            r
        }
    )*};
}

fn opt_expr(o: Option<Expr>) -> Obj {
    match o {
        None => Obj::boxed(0),
        Some(e) => Obj::ctor(1, [lean_abi::obj::into_obj(e)], 0),
    }
}

meta_fn!("Lean.Meta.synthInstanceCore?", fn l_Lean_Meta_synthInstanceCore_x3f(ty, size), owned [ty, size], |m| {
    si::synth_instance_core(m, unsafe { own(ty) }, max_result_size(size)).map(opt_expr)
});
meta_fn!("Lean.Meta.synthInstance?", fn l_Lean_Meta_synthInstance_x3f(ty, size), owned [ty, size], |m| {
    si::synth_instance_opt(m, unsafe { own(ty) }, max_result_size(size)).map(opt_expr)
});
meta_fn!("Lean.Meta.trySynthInstance", fn l_Lean_Meta_trySynthInstance(ty, size), owned [ty, size], |m| {
    si::try_synth_instance(m, unsafe { own(ty) }, max_result_size(size))
});
meta_fn!("Lean.Meta.synthInstance", fn l_Lean_Meta_synthInstance(ty, size), owned [ty, size], |m| {
    si::synth_instance(m, unsafe { own(ty) }, max_result_size(size))
});
meta_fn!("Lean.Meta.throwFailedToSynthesize", fn l_Lean_Meta_throwFailedToSynthesize(ty), owned [ty], |m| {
    si::throw_failed_to_synthesize::<Expr>(m, &unsafe { own(ty) })
});

meta_boxed! {
    l_Lean_Meta_synthInstanceCore_x3f___boxed => l_Lean_Meta_synthInstanceCore_x3f(ty, size);
    l_Lean_Meta_synthInstance_x3f___boxed => l_Lean_Meta_synthInstance_x3f(ty, size);
    l_Lean_Meta_trySynthInstance___boxed => l_Lean_Meta_trySynthInstance(ty, size);
    l_Lean_Meta_synthInstance___boxed => l_Lean_Meta_synthInstance(ty, size);
    l_Lean_Meta_throwFailedToSynthesize___boxed => l_Lean_Meta_throwFailedToSynthesize(ty);
}

/// The ported entry points, referenced from the binary so the linker keeps them.
pub fn ported() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_synthInstanceCore_x3f as *const (),
        l_Lean_Meta_synthInstanceCore_x3f___boxed as *const (),
        l_Lean_Meta_synthInstance_x3f as *const (),
        l_Lean_Meta_synthInstance_x3f___boxed as *const (),
        l_Lean_Meta_trySynthInstance as *const (),
        l_Lean_Meta_trySynthInstance___boxed as *const (),
        l_Lean_Meta_synthInstance as *const (),
        l_Lean_Meta_synthInstance___boxed as *const (),
        l_Lean_Meta_throwFailedToSynthesize as *const (),
        l_Lean_Meta_throwFailedToSynthesize___boxed as *const (),
    ]
}
