(** The ordered accepting commit path constructs one shared trace and
    all actual acquisition receipts from its own successive calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseCommitState SourcePromiseAcceptedCommit
 SourcePromiseFullCaller SourcePromiseSchedulerExecution SourcePromiseSchedulerTraceJoin.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseAcceptedTrace.
Module S:=SourcePromiseSchedulerExecution.
Module C:=SourcePromiseCommitState.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat)(vis:list nat).
Theorem retained before after key packet:
 (forall endpoint,In endpoint before->In endpoint after)->
 SourcePromiseFullCaller.Returned mode fuel pins ds hash parts base gate jobs before key packet->
 SourcePromiseFullCaller.Returned mode fuel pins ds hash parts base gate jobs after key packet.
Proof.
 intros Included(selfPacket & s & liveBefore & selfBefore & countersBefore & t0 & ts & te & t1 & endpoint & liveAfter & selfAfter & countersAfter & Call & Member).
 exists selfPacket,s,liveBefore,selfBefore,countersBefore,t0,ts,te,t1,endpoint,liveAfter,selfAfter,countersAfter.
 split;[exact Call|apply Included;exact Member].
Qed.
Theorem acquired key before visits after packet:C.Acquire mode fuel pins ds hash parts base gate jobs key before visits after packet->
 SourcePromiseFullCaller.Returned mode fuel pins ds hash parts base gate jobs visits key packet.
Proof.
 intros(selfPacket & t0 & ts & te & t1 & Trace & Call).
 exists selfPacket,(S.body(C.shared before)),(C.live before),(C.self before),(C.counters before),t0,ts,te,t1,
 (C.shared after),(C.live after),(C.self after),(C.counters after).
 split;[exact Call|eapply SourcePromiseSchedulerTraceJoin.last;exact Trace].
Qed.
Theorem history rest k i c fe pend before after packets installed:
 SourcePromiseAcceptedCommit.Run mode fuel pins ds hash parts base gate jobs vis rest k i c fe pend before after packets installed->
 exists visits,S.Trace mode fuel pins ds hash parts base gate jobs(C.shared before)visits(C.shared after) /\
 forall index packet,nth_error packets index=Some packet->
 SourcePromiseFullCaller.Returned mode fuel pins ds hash parts base gate jobs visits(k+index)packet.
Proof.
 intro Run;induction Run as[k i c fe pend s|d rest k i c fe pend before prefix mid after constants tables group packets installed Counter Acquire Tail IH].
 - exists[C.shared s];split;[constructor|intros index packet At;destruct index;discriminate].
 - destruct IH as[suffix[Suffix Calls]].
   pose proof Acquire as Details;destruct Details as(selfPacket & t0 & ts & te & t1 & Prefix & Call).
   destruct(SourcePromiseSchedulerTraceJoin.append mode fuel pins ds hash parts base gate jobs
   (C.shared before)prefix(C.shared mid)Prefix suffix(C.shared after)Suffix)as[visits[Trace[First Second]]].
   exists visits;split;[exact Trace|intros[|index]packet At].
   + cbn[nth_error]in At;injection At as Equal;subst packet;rewrite Nat.add_0_r.
     eapply retained;[exact First|eapply acquired;exact Acquire].
   + cbn[nth_error]in At;replace(k+S index)with(S k+index)by lia.
     eapply retained;[exact Second|apply Calls;exact At].
Qed.
End Program.
End SourcePromiseAcceptedTrace.
