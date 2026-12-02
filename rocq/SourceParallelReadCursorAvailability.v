(** Actual cursor claims, local decrements and saturation steps restore
    the invoking worker's count and cursor availability. These facts
    allow another source nextReady iteration after this one. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelReadCalls
 SourceParallelRuntimeControlledCursor SourceParallelRuntimeControlledConsume SourceParallelRuntimeControlledSkip
 SourceParallelRuntimeCursorCountReady SourceParallelRuntimeCursorLocal SourceParallelRuntimeCursorFresh
 SourceParallelRuntimeCursorBranch SourceParallelCallerMachine SourceParallelInstallBody
 SourceSchedulerControlledCounterAvailability SourceSchedulerControlledCounterFrames
 SourceSchedulerControlledCursorClaim SourceSchedulerControlledCursorSkip SourceSchedulerCursorRecordEntry
 SourceSchedulerCursorRecordTicks SourceSchedulerLocalCursor SourceSchedulerQueueActorReleaseEntry
 SourceTypedRefGetCall SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceParallelReadCursorAvailability.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Module W:=SourceSchedulerLocalCursor.
Module CE:=SourceSchedulerCursorRecordEntry.
Module CT:=SourceSchedulerCursorRecordTicks.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Section Program.
Context(T:Type).
Definition Ready owner s:=RE.Ready SourceParallelInstallBody.Packet owner(Q.scheduler T s) /\
 SourceTypedRefGetCall.Available nat nat owner(CT.reference SourceParallelInstallBody.Packet(Q.scheduler T s)).
Theorem claim ds owner before after key:
 SourceParallelRuntimeControlledCursor.Call T ds owner before after key->
 Ready owner before->Ready owner after.
Proof.
 intros Call[Counts Cursor];split.
 - exact(SourceParallelRuntimeCursorCountReady.ready T ds owner owner before after key Call Counts).
 - destruct Call as[physical[Claim Frame]];subst after.
   destruct Claim as(raw & events & Invoke & Ticks & Reply & Tail).
   change(SourceTypedRefGetCall.Available nat nat owner(CT.reference SourceParallelInstallBody.Packet physical)).
   right;exists(inr key);exact Reply.
Qed.
Theorem consume ds hash base gate jobs owner key before after answer:
 R.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeControlledConsume.Call T owner key before after answer->
 Ready owner before->Ready owner after.
Proof.
 intros[Physical Pending][physical[Call Frame]][Counts Cursor];subst after;split.
 - exact(SourceSchedulerControlledCounterAvailability.consume SourceParallelInstallBody.Packet hash base gate ds jobs
    owner key _ _ _ (proj1 Physical)(proj1(proj2 Physical))Counts Call).
 - destruct(SourceSchedulerControlledCounterFrames.consume SourceParallelInstallBody.Packet owner key _ _ _ Call)
    as[local[Take[At Rest]]].
   change(SourceTypedRefGetCall.Available nat nat owner(W.reference(CE.cursor SourceParallelInstallBody.Packet physical))).
   rewrite At;unfold W.consume in Take.
   destruct(W.blocks(CE.cursor SourceParallelInstallBody.Packet(Q.scheduler T before))owner)as[lo hi]eqn:Block.
   change(match W.blocks(CE.cursor SourceParallelInstallBody.Packet(Q.scheduler T before))owner with
    |(lo,hi)=>if lo<?hi then Some(W.mkState(W.reference(CE.cursor SourceParallelInstallBody.Packet(Q.scheduler T before)))
      (SourceSchedulerBlockOwnership.SourceSchedulerBlockOwnership.replace(W.blocks(CE.cursor SourceParallelInstallBody.Packet(Q.scheduler T before)))owner(S lo,hi))
      (lo::W.used(CE.cursor SourceParallelInstallBody.Packet(Q.scheduler T before))),lo)else None end=Some(local,key))in Take.
   rewrite Block in Take;destruct(lo<?hi);[|discriminate].
   injection Take as Local Key;subst local;exact Cursor.
Qed.
Theorem skip owner before after:
 SourceParallelRuntimeControlledSkip.Call T owner before after->Ready owner before->Ready owner after.
Proof.
 intros[physical[[Empty Changed]Frame]][Counts Cursor];subst after physical;split.
 - exact Counts.
 - change(SourceTypedRefGetCall.Available nat nat owner(W.reference(W.skip owner(CE.cursor SourceParallelInstallBody.Packet(Q.scheduler T before))))).
   unfold W.skip;destruct(W.blocks(CE.cursor SourceParallelInstallBody.Packet(Q.scheduler T before))owner);exact Cursor.
Qed.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem local owner low high before after ready:
 R.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeCursorLocal.Executed T owner low high before after ready->
 Ready owner before->Ready owner after.
Proof. intros Valid[Block[Inside Call]]Available;eapply consume;[exact Valid|exact Call|exact Available]. Qed.
Theorem fresh owner low high before after events choice:
 R.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeCursorFresh.Executed T ds owner low high before after events choice->
 Ready owner before->Ready owner after.
Proof.
 intros Valid[Block[Empty[middle[key[Claim Branch]]]]]Available.
 pose proof(claim ds owner before middle key Claim Available)as MiddleReady.
 destruct(SourceParallelRuntimeControlledCursor.actual T mode fuel pins ds hash parts base gate jobs owner before middle key Claim)as[visits Actual].
 assert(MiddleValid:R.Valid T ds hash base gate jobs middle).
 { eapply(R.history T mode fuel pins ds hash parts base gate jobs before visits middle);[apply R.included;exact Actual|exact Valid]. }
 destruct(key<?length ds).
 - destruct Branch as[ready[Local Rest]];eapply local;[exact MiddleValid|exact Local|exact MiddleReady].
 - destruct Branch as[Skip Rest];eapply skip;[exact Skip|exact MiddleReady].
Qed.
Theorem branch owner low high before after events choice:
 R.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeCursorBranch.Executed T ds owner low high before after events choice->
 Ready owner before->Ready owner after.
Proof.
 intro Valid;unfold SourceParallelRuntimeCursorBranch.Executed;destruct(low<?high);intros Run Available.
 - destruct Run as[ready[Local Rest]];eapply local;[exact Valid|exact Local|exact Available].
 - eapply fresh;[exact Valid|exact Run|exact Available].
Qed.
End Program.
End SourceParallelReadCursorAvailability.
Print Assumptions SourceParallelReadCursorAvailability.consume.
Print Assumptions SourceParallelReadCursorAvailability.branch.
