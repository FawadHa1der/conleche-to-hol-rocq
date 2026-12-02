(** nextReady's fresh-block branch executes the actual cursor claim,
    then its selected counter call or the saturated pure cursor step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledCursor
 SourceParallelRuntimeControlledSkip SourceParallelRuntimeCursorCountReady
 SourceParallelRuntimeCursorLocal SourceParallelRuntimeAppend
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourcePromiseCallerPhysical
 SourceSchedulerCursorRecordEntry SourceSchedulerCursorRecordTicks
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerLocalCursor SourceSchedulerCursorCalls
 SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace SourceParallelInstallBody SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeCursorFresh.
Module N:=SourceSchedulerNextReadyControl.
Module C:=SourceSchedulerCursorCalls.
Section Result.
Context(T:Type).
Definition cursor s:=SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T s)).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Executed owner low high before after events choice:=
 SourceSchedulerLocalCursor.blocks(cursor before)owner=(low,high) /\ high<=low /\
 exists middle key,SourceParallelRuntimeControlledCursor.Call T ds owner before middle key /\
 if key<?length ds then exists ready,
  SourceParallelRuntimeCursorLocal.Executed T owner key(C.next(length ds)key)middle after ready /\
  events=[N.StartClaim;N.Claimed key;N.Decremented ready] /\
  choice=N.mkState(S key)(C.next(length ds)key)(if ready then N.Returned(Some key)else N.Stop)
 else SourceParallelRuntimeControlledSkip.Call T owner middle after /\
  events=[N.StartClaim;N.Claimed key] /\ choice=N.mkState(S key)(C.next(length ds)key)N.Request.
Theorem actual owner low high before after events choice:Executed owner low high before after events choice->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[Block[Empty[middle[key[Claim Branch]]]]].
 destruct(SourceParallelRuntimeControlledCursor.actual T mode fuel pins ds hash parts base gate jobs owner before middle key Claim)
  as[first First].
 assert(Tail:exists last,SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs middle last after).
 { destruct(key<?length ds).
   - destruct Branch as[ready[Local Rest]];exact(SourceParallelRuntimeCursorLocal.actual T mode fuel pins ds hash parts base gate jobs owner _ _ _ _ _ Local).
   - destruct Branch as[Skip Rest];exact(SourceParallelRuntimeControlledSkip.actual T mode fuel pins ds hash parts base gate jobs owner _ _ Skip). }
 destruct Tail as[last Last];destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)
  as[visits[Run Rest]];exists visits;exact Run.
Qed.
Theorem control owner low high before after events choice:Executed owner low high before after events choice->
 SourceSchedulerNextReadyTrace.Runs(length ds)(N.mkState low high N.Cursor)events choice.
Proof.
 intros[Block[Empty[middle[key[Claim Branch]]]]].
 assert(Start:N.advance(length ds)(N.mkState low high N.Cursor)N.StartClaim=Some(N.mkState low high N.Claim)).
 { cbn[N.advance N.phase N.lo N.hi N.next];apply Nat.ltb_ge in Empty;rewrite Empty;reflexivity. }
 destruct(key<?length ds)eqn:Inside.
 - destruct Branch as[ready[Local[Events Choice]]];subst events choice.
   eapply SourceSchedulerNextReadyTrace.more;[exact Start|eapply SourceSchedulerNextReadyTrace.two].
   + exact(N.fresh(length ds)low high key).
   + unfold N.selected;rewrite Inside;reflexivity.
 - destruct Branch as[Skip[Events Choice]];subst events choice.
   eapply SourceSchedulerNextReadyTrace.two;[exact Start|].
   cbn[N.advance N.phase];unfold N.selected;rewrite Inside;reflexivity.
Qed.
Theorem block stride programs prefix owner low high before after events choice:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Executed owner low high before after events choice->
 SourceSchedulerLocalCursor.blocks(cursor after)owner=(N.lo choice,N.hi choice).
Proof.
 intros Prefix[Block[Empty[middle[key[Claim Branch]]]]].
 destruct(key<?length ds)eqn:Inside.
 - destruct Branch as[ready[Local[Events Choice]]];subst choice;cbn[N.lo N.hi].
   exact(SourceParallelRuntimeCursorLocal.block T owner _ _ _ _ _ Local).
 - destruct Branch as[Skip[Events Choice]];subst choice;cbn[N.lo N.hi].
   destruct(SourceParallelRuntimeControlledCursor.bounds T mode fuel pins ds hash parts base gate jobs
    stride programs prefix owner before middle key Prefix Claim)as[Bound At].
   exact(SourceParallelRuntimeControlledSkip.block T owner middle after key(C.next(length ds)key)Skip At).
Qed.
Theorem complete stride programs prefix owner low high before:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))->
 SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before)))->
 SourceSchedulerLocalCursor.blocks(cursor before)owner=(low,high)->high<=low->
 exists after events choice,Executed owner low high before after events choice.
Proof.
 intros Prefix Ready Available Block Empty.
 destruct(SourceParallelRuntimeControlledCursor.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix owner before Prefix Available)
  as[middle[key Claim]].
 destruct(SourceParallelRuntimeControlledCursor.bounds T mode fuel pins ds hash parts base gate jobs
  stride programs prefix owner before middle key Prefix Claim)as[Bound At].
 pose proof(SourceParallelRuntimeCursorCountReady.ready T ds owner owner before middle key Claim Ready)as MiddleReady.
 destruct(SourceParallelRuntimeControlledCursor.actual T mode fuel pins ds hash parts base gate jobs owner before middle key Claim)as[first First].
 destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as[joined[History Rest]].
 destruct(Nat.lt_ge_cases key(length ds))as[Inside|Outside].
 - destruct(SourceParallelRuntimeCursorLocal.complete T mode fuel pins ds hash parts base gate jobs
    stride programs joined owner key(C.next(length ds)key)middle History MiddleReady At(C.advances _ _ Inside))
    as[after[ready Local]].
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
End Result.
End SourceParallelRuntimeCursorFresh.
Print Assumptions SourceParallelRuntimeCursorFresh.actual.
Print Assumptions SourceParallelRuntimeCursorFresh.control.
Print Assumptions SourceParallelRuntimeCursorFresh.complete.
