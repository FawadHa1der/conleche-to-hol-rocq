(** The entire original walk suffix dispatches on the physical expression
    constructor and exposes the exact constant or recursive arm call. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPackKey AguaLArenaPairFields AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprViewProjection
 AguaLArenaLevelColumnCode AguaLArenaHandleTagTable AguaLHoistExprPayload AguaLHoistWalkTailCode
 AguaLHoistWalkTailHead AguaLHoistWalkArms AguaLHoistWalkCases.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPackKey AguaLArenaPairFields AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprViewProjection
 AguaLArenaLevelColumnCode AguaLArenaHandleTagTable AguaLHoistExprPayload AguaLHoistWalkTailCode
 AguaLHoistWalkTailHead AguaLHoistWalkArms AguaLHoistWalkCases.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistWalkTail.
Local Opaque U W handleTagWord handleTierWord handleIndexWord.
Theorem result_frame p k node before after signal final:
 heap after=heap before->(forall i,(i<7)%nat->locals after i=locals before i)->
 branchResult p k node after signal final->branchResult p k node before signal final.
Proof.
 intros Heap Locals Result;destruct node;cbn[branchResult]in *.
 all:first[exact(call_frame p k _ before after signal final Heap Locals Result)|exact(note_frame p k _ before after signal final Heap Locals Result)|idtac].
 all:destruct Result as[Signal Memory];rewrite(Locals 5%nat ltac:(lia))in Signal;rewrite Heap in Memory;exact(conj Signal Memory).
Qed.
Theorem tail p k node s signal final:
 physicalExprView(heap s)(locals s 0)=Some node->
 step p k(walkTail arenaTagTable)s=Ok(signal,final)->branchResult p k node s signal final.
Proof.
 intros View Run;pose proof(physical_payload _ _ _ View)as[Tag Payload].
 apply AguaLHoistWalkTailHead.head in Run.
 assert(TagState:locals(walkState arenaTagTable s)11=W(nodeTag node))by(exact Tag).
 assert(Field:constantField node(walkState arenaTagTable s)).
 { destruct node;cbn[constantField];try exact I.
   cbn[recordPayload runtimeIndex]in Payload;unfold packedFieldLow,packedFieldHigh,field,address in Payload;
   cbn[constructorSchema recordArray recordWidth]in Payload;rewrite unit_field_index in Payload;exact(proj1 Payload). }
 pose proof(AguaLHoistWalkCases.cases p k node(walkState arenaTagTable s)signal final TagState Field Run)as Result.
 apply(result_frame p k node s(walkState arenaTagTable s)signal final);[reflexivity|apply AguaLHoistWalkTailHead.arguments|exact Result].
Qed.
End AguaLHoistWalkTail.
Print Assumptions AguaLHoistWalkTail.tail.
