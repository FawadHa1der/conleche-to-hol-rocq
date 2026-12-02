(** Fresh cursor selection retains its original call definition. Its
    completion and returned block use the extended runtime invariant,
    allowing the worker to revisit this branch after waiting. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceParallelReadCursorCalls SourceParallelReadCursorLocal
 SourceParallelReadCalls SourceParallelRuntimeReadMachine SourceParallelRuntimeCursorFresh
 SourceParallelRuntimeControlledCursor SourceParallelRuntimeControlledSkip SourceParallelRuntimeCursorLocal
 SourceParallelRuntimeCursorCountReady SourceSchedulerCursorRecordTicks SourceSchedulerLocalCursor
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerCursorCalls SourceSchedulerNextReadyControl
 SourceParallelInstallBody SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadCursorFresh.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Module N:=SourceSchedulerNextReadyControl.
Module C:=SourceSchedulerCursorCalls.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem block owner low high before after events choice:
 R.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeCursorFresh.Executed T ds owner low high before after events choice->
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorFresh.cursor T after)owner=(N.lo choice,N.hi choice).
Proof.
 intros Valid[Block[Empty[middle[key[Claim Branch]]]]].
 destruct(key<?length ds)eqn:Inside.
 - destruct Branch as[ready[Local[Events Choice]]];subst choice;cbn[N.lo N.hi].
   exact(SourceParallelRuntimeCursorLocal.block T owner _ _ _ _ _ Local).
 - destruct Branch as[Skip[Events Choice]];subst choice;cbn[N.lo N.hi].
   destruct(SourceParallelReadCursorCalls.cursor_bounds T ds hash base gate jobs owner before middle key Valid Claim)as[Bound At].
   exact(SourceParallelRuntimeControlledSkip.block T owner middle after key(C.next(length ds)key)Skip At).
Qed.
Theorem complete owner low high before:
 R.Valid T ds hash base gate jobs before->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner(Q.scheduler T before)->
 SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet(Q.scheduler T before))->
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorFresh.cursor T before)owner=(low,high)->high<=low->
 exists after events choice,SourceParallelRuntimeCursorFresh.Executed T ds owner low high before after events choice.
Proof.
 intros Valid Ready Available Block Empty.
 destruct(SourceParallelReadCursorCalls.cursor_complete T ds hash base gate jobs owner before Valid Available)as[middle[key Claim]].
 destruct(SourceParallelReadCursorCalls.cursor_bounds T ds hash base gate jobs owner before middle key Valid Claim)as[Bound At].
 pose proof(SourceParallelRuntimeCursorCountReady.ready T ds owner owner before middle key Claim Ready)as MiddleReady.
 destruct(SourceParallelRuntimeControlledCursor.actual T mode fuel pins ds hash parts base gate jobs owner before middle key Claim)as[first First].
 assert(MiddleValid:R.Valid T ds hash base gate jobs middle).
 { eapply(R.history T mode fuel pins ds hash parts base gate jobs before first middle);[apply R.included;exact First|exact Valid]. }
 destruct(Nat.lt_ge_cases key(length ds))as[Inside|Outside].
 - destruct(SourceParallelReadCursorLocal.complete T ds hash base gate jobs owner key(C.next(length ds)key)middle
    MiddleValid MiddleReady At(C.advances _ _ Inside))as[after[ready Local]].
   exists after,[N.StartClaim;N.Claimed key;N.Decremented ready],(N.mkState(S key)(C.next(length ds)key)(if ready then N.Returned(Some key)else N.Stop)).
   split;[exact Block|split;[exact Empty|exists middle,key;split;[exact Claim|]]].
   apply Nat.ltb_lt in Inside;rewrite Inside;exists ready;split;[exact Local|split;reflexivity].
 - assert(Equal:key=length ds)by lia;subst key;rewrite C.saturated in At.
   destruct(SourceParallelRuntimeControlledSkip.complete T owner middle(length ds)(length ds)At(Nat.le_refl _))as[after Skip].
   exists after,[N.StartClaim;N.Claimed(length ds)],(N.mkState(S(length ds))(C.next(length ds)(length ds))N.Request).
   split;[exact Block|split;[exact Empty|exists middle,(length ds);split;[exact Claim|]]].
   rewrite Nat.ltb_irrefl;split;[exact Skip|split;reflexivity].
Qed.
End Program.
End SourceParallelReadCursorFresh.
Print Assumptions SourceParallelReadCursorFresh.block.
Print Assumptions SourceParallelReadCursorFresh.complete.
