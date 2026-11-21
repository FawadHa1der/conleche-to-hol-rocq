(** Parameter-vector readiness follows from the real capacity checks and
    zeroed loaded heap; all actual front_init child footprints preserve it. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage
 AguaLPresizeTables AguaLPresizeFrame AguaLArenaInitialStore AguaLArenaSchemas AguaLArenaProtectedMemory
 AguaLArenaProtectedObservations AguaLFrontIdFrame AguaLFrontParamPutRoom.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage
 AguaLPresizeTables AguaLPresizeFrame AguaLArenaInitialStore AguaLArenaSchemas AguaLArenaProtectedMemory
 AguaLArenaProtectedObservations AguaLFrontIdFrame AguaLFrontParamPutRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInitialParams.
Theorem param_ready_array m final:words final(tier0 68)=words m(tier0 68)->ParamReady m->ParamReady final.
Proof. intros Array Ready;unfold ParamReady,ParamSmall,readWord in *;rewrite Array;exact Ready. Qed.
Theorem constructor_param_ready c m final:ConstructorFrame c m final->ParamReady m->ParamReady final.
Proof.
 intros Frame Ready;apply param_ready_array with(m:=m);[|exact Ready].
 apply(frame_arrays _ _ _ _ _ Frame);destruct c;discriminate.
Qed.
Theorem front_id_param_ready m final:FrontIdFrame m final->ParamReady m->ParamReady final.
Proof.
 intros Frame Ready;apply param_ready_array with(m:=m);[|exact Ready].
 apply(front_id_arrays _ _ Frame);[unfold FrontIdArray;simpl;intuition discriminate|discriminate].
Qed.
Theorem presized_param_ready slots input pins size mode value byteArray:
 In(CapacitySlot(tier0 68)false)slots->CapacitiesN slots(setGlobal(loadHeap input pins size)mode value)->
 ParamReady(presizeTablesMem(setGlobal(loadHeap input pins size)mode value)byteArray 5 28 30).
Proof.
 intros Member[Slots[Control[Decl[Params Rest]]]].
 apply Forall_forall with(x:=CapacitySlot(tier0 68)false)in Slots;[|exact Member].
 destruct Slots as[Bound _];change(Z.of_nat(List.length(words(setGlobal(loadHeap input pins size)mode value)(tier0 68)))<4611686018427387904)in Bound.
 split.
 - unfold ParamSmall;rewrite(header_sizes(presize_tables_header_frame _ byteArray 5 28 30));unfold wordModulus;lia.
 - rewrite presized_read_untouched by(simpl;intuition discriminate).
   change(U(W 0))with 0;rewrite(header_sizes(presize_tables_header_frame _ byteArray 5 28 30));lia.
Qed.
End AguaLFrontInitialParams.
Print Assumptions AguaLFrontInitialParams.presized_param_ready.
