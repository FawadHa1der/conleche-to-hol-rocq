(** Allocation preserves the existing order-vector interpretation below
    the incoming frontier, separately from the closure-write Outside frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLFrontParamPutRoom AguaLPrepareUsedMeaning AguaLHoistFrame AguaLHoistOrderedRows
 AguaLHoistDeclarationFrame AguaLHoistNamesFrame AguaLHoistUniverseFrame AguaLHoistExprFrame AguaLHoistEnvironment
 AguaLAllocationFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLFrontParamPutRoom AguaLPrepareUsedMeaning AguaLHoistFrame AguaLHoistOrderedRows
 AguaLHoistEnvironment AguaLAllocationFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLAllocationEnvironment.
Local Opaque U W add readWord.
Theorem rows names levels lists graph before after order total declarations:
 AllocationFrame before after->NameStores names before->UniverseListsObserved lists before->ExprObserved graph before->
 ParamReady before->U total=Z.of_nat(List.length declarations)->U order+U total<=U(frontier before)->
 OrderedRows levels before order declarations->OrderedRows levels after order declarations.
Proof.
 intros Frame Names Lists Graph Params Total Below Rows position declaration Found.
 destruct(Rows position declaration Found)as[row[Read Meaning]];exists row;split.
 - assert(Bound:(position<List.length declarations)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
   assert(Position:U(W(Z.of_nat position))=Z.of_nat position).
   { apply(preparation_index_unsigned total position);rewrite Total;lia. }
   rewrite(allocation_prefix _ _ Frame).
   + exact Read.
   + rewrite add_unsigned,Position,Z.mod_small;pose proof(U_range order);pose proof(U_range(frontier before));lia.
 - exact(AguaLHoistDeclarationFrame.row names levels lists graph before after row declaration
    (allocation_hoist _ _ Frame)Names Lists Graph Params Meaning).
Qed.
Theorem environment names levels lists graph nameTable lookup order target total declarations before after:
 AllocationFrame before after->U order+U total<=U(frontier before)->
 Environment names levels lists graph nameTable lookup order target total declarations before->
 Environment names levels lists graph nameTable lookup order target total declarations after.
Proof.
 intros Frame Below[Names Lists Graph Params Index Bounded Rows Total Order];constructor.
 - exact(AguaLHoistNamesFrame.stores names before after(allocation_hoist _ _ Frame)Names).
 - exact(AguaLHoistUniverseFrame.observed lists before after(allocation_hoist _ _ Frame)Lists).
 - exact(AguaLHoistExprFrame.observed graph before after(allocation_hoist _ _ Frame)Graph).
 - exact(AguaLHoistDeclarationFrame.parameters before after(allocation_hoist _ _ Frame)Params).
 - exact(AguaLHoistNamesFrame.index names before after nameTable lookup(allocation_hoist _ _ Frame)Names Index).
 - exact Bounded.
 - exact(rows names levels lists graph before after order total declarations Frame Names Lists Graph Params Total Below Rows).
 - exact Total.
 - exact Order.
Qed.
End AguaLAllocationEnvironment.
Print Assumptions AguaLAllocationEnvironment.environment.
