(** The concrete state carried between outer operation rows. Allocation
    advances only its scratch frontier and retains this complete state. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistTargetBounds X64Words AguaL AguaLArenaMemory
 AguaLArenaNameStores AguaLRomNamesPins AguaLPrepFrontWriteMeaning AguaLHoistFrame AguaLHoistPinNamesFrame
 AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistNoteState AguaLAllocationFrame AguaLAllocationReady
 AguaLAllocationEnvironment AguaLAllocationNoteState.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLRomNamesPins
 AguaLPrepFrontWriteMeaning AguaLHoistFrame AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistNoteState
 AguaLAllocationFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistOperationState.
Record Retained names levels lists graph nameTable pins order target stack total declarations sourceIndex targets table seen m:Prop:={
 retained_environment:Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations m;
 retained_ready:Ready graph nameTable table seen m;
 retained_note:NoteState m target stack total(W 0)targets[];
 retained_pins:NamesPinned m(W 1)pins;
 retained_frontier:U stack+U total<=U(frontier m);
 retained_bounds:SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)targets
}.
Local Opaque U W add readWord.
Theorem allocation names levels lists graph nameTable pins order target stack total declarations sourceIndex targets table seen before after:
 AllocationFrame before after->
 Retained names levels lists graph nameTable pins order target stack total declarations sourceIndex targets table seen before->
 Retained names levels lists graph nameTable pins order target stack total declarations sourceIndex targets table seen after.
Proof.
 intros Frame[Env Ready Note Pins Frontier Bounds];constructor.
 - apply(AguaLAllocationEnvironment.environment names levels lists graph nameTable(SourceHoistIndex.build declarations)
    order target total declarations before after Frame);[|exact Env].
   pose proof(environment_order _ _ _ _ _ _ _ _ _ _ _ Env).
   pose proof(proj1(state_workspace _ _ _ _ _ _ _ Note));pose proof(U_range total);lia.
 - exact(AguaLAllocationReady.ready graph nameTable table seen before after Frame Ready).
 - exact(AguaLAllocationNoteState.empty_stack before after target stack total targets Frame Frontier Note).
 - exact(AguaLHoistPinNamesFrame.ordered names before after(W 1)pins
    (environment_names _ _ _ _ _ _ _ _ _ _ _ Env)(allocation_hoist _ _ Frame)
    (allocation_arrays _ _ Frame(tier0 128)ltac:(discriminate)ltac:(discriminate))Pins).
 - pose proof(allocation_monotone _ _ Frame);lia.
 - exact Bounds.
Qed.
Theorem advance names levels lists graph nameTable pins order target stack total declarations sourceIndex targets table seen m:
 Retained names levels lists graph nameTable pins order target stack total declarations sourceIndex targets table seen m->
 Retained names levels lists graph nameTable pins order target stack total declarations(Datatypes.S sourceIndex)targets table seen m.
Proof.
 intros[Env Ready Note Pins Frontier Bounds];constructor;try assumption.
 apply(SourceHoistTargetBounds.weaken(Datatypes.S sourceIndex)(Datatypes.S(Datatypes.S sourceIndex))targets);[lia|exact Bounds].
Qed.
End AguaLHoistOperationState.
Print Assumptions AguaLHoistOperationState.allocation.
