(** The ordered accepting commit path constructs one shared trace and
    all actual acquisition receipts from its own successive calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseFineCommitState 
 SourcePromiseFineFullCaller SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerTraceJoin.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineCallReceipt.
Module S:=SourcePromiseFineSchedulerExecution.
Module C:=SourcePromiseFineCommitState.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat)(vis:list nat).
Theorem retained before after key packet:
 (forall endpoint,In endpoint before->In endpoint after)->
 SourcePromiseFineFullCaller.Returned mode fuel pins ds hash parts base gate jobs before key packet->
 SourcePromiseFineFullCaller.Returned mode fuel pins ds hash parts base gate jobs after key packet.
Proof.
 intros Included(selfPacket & s & liveBefore & selfBefore & countersBefore & t0 & ts & te & t1 & endpoint & liveAfter & selfAfter & countersAfter & Call & Member).
 exists selfPacket,s,liveBefore,selfBefore,countersBefore,t0,ts,te,t1,endpoint,liveAfter,selfAfter,countersAfter.
 split;[exact Call|apply Included;exact Member].
Qed.
Theorem acquired key before visits after packet:C.Acquire mode fuel pins ds hash parts base gate jobs key before visits after packet->
 SourcePromiseFineFullCaller.Returned mode fuel pins ds hash parts base gate jobs visits key packet.
Proof.
 intros(selfPacket & t0 & ts & te & t1 & Trace & Call).
 exists selfPacket,(S.body(C.shared before)),(C.live before),(C.self before),(C.counters before),t0,ts,te,t1,
 (C.shared after),(C.live after),(C.self after),(C.counters after).
 split;[exact Call|eapply SourcePromiseFineSchedulerTraceJoin.last;exact Trace].
Qed.
End Program.
End SourcePromiseFineCallReceipt.
