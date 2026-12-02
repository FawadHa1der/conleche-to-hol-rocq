(** The saturated cursor branch runs in the same shared runtime and
    advances only its worker-local block. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceSchedulerControlledCursorSkip
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourcePromiseCallerAmbient
 SourcePromiseCallerPhysical SourceParallelInstallBody SourceSchedulerRecordTrace
 SourceSchedulerLocalCursor SourceSchedulerCursorRecordEntry.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledSkip.
Section Result.
Context(T:Type).
Definition changed before physical:=SourceParallelCallerMachine.scheduled T before
 (SourcePromiseCallerAmbient.scheduled(SourceParallelCallerMachine.caller T before)physical).
Definition Call owner before after:=exists physical,
 SourceSchedulerControlledCursorSkip.Call SourceParallelInstallBody.Packet owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))physical /\
 after=changed before physical.
Theorem actual mode fuel pins ds hash parts base gate jobs owner before after:Call owner before after->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[physical[Skip After]].
 pose proof(SourceSchedulerControlledCursorSkip.actual SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ Skip)as Primitive.
 pose proof(SourceSchedulerRecordTrace.lift SourceParallelInstallBody.Packet hash base gate ds jobs _ _ Primitive)as Records.
 pose proof(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Records(SourceParallelCallerMachine.caller T before)eq_refl)as Body.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits;rewrite After;exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run).
Qed.
Theorem complete owner before low high:
 SourceSchedulerLocalCursor.blocks(SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before)))owner=(low,high)->high<=low->
 exists after,Call owner before after.
Proof.
 intros Block Empty;destruct(SourceSchedulerControlledCursorSkip.complete SourceParallelInstallBody.Packet owner _ low high Block Empty)
  as[physical Skip];exists(changed before physical);exists physical;split;[exact Skip|reflexivity].
Qed.
Theorem block owner before after low high:Call owner before after->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before)))owner=(low,high)->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after)))owner=(S low,high).
Proof.
 intros[physical[Skip After]]Block;rewrite After;
 exact(SourceSchedulerControlledCursorSkip.block SourceParallelInstallBody.Packet owner _ _ low high Skip Block).
Qed.
End Result.
End SourceParallelRuntimeControlledSkip.
Print Assumptions SourceParallelRuntimeControlledSkip.actual.
Print Assumptions SourceParallelRuntimeControlledSkip.complete.
