(** Successful ordered source acquisitions derive complete delivery for
    the packet vector they construct, in their one actual shared trace. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseCommitState SourcePromiseAcceptedCommit SourcePromiseAcceptedTrace
 SourcePromiseAcceptedFold SourcePromiseFullCaller SourcePromiseSchedulerExecution SourceDiagnosticInstallPacket SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseAcceptedDelivered.
Module C:=SourcePromiseCommitState.
Module S:=SourcePromiseSchedulerExecution.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat)(vis:list nat).
Theorem initialized before after packets installed:
 C.shared before=S.initial ds hash base gate jobs->
 SourcePromiseAcceptedCommit.Run mode fuel pins ds hash parts base gate jobs vis ds 0 0 0(SourceIndex.make Env_empty)[]before after packets installed->
 exists visits,S.Trace mode fuel pins ds hash parts base gate jobs(S.initial ds hash base gate jobs)visits(C.shared after) /\
 SourcePromiseFullCaller.Delivered mode fuel pins ds hash parts base gate jobs visits(map(@Some SourceDiagnosticInstallPacket.Packet)packets).
Proof.
 intros Initial Run.
 pose proof(SourcePromiseAcceptedFold.size mode fuel pins ds hash parts base gate jobs vis ds 0 0 0(SourceIndex.make Env_empty)[]before after packets installed Run)as Size.
 destruct(SourcePromiseAcceptedTrace.history mode fuel pins ds hash parts base gate jobs vis ds 0 0 0(SourceIndex.make Env_empty)[]before after packets installed Run)
 as[visits[Trace Calls]];exists visits;split;[rewrite Initial in Trace;exact Trace|].
 intros key Inside;destruct(nth_error packets key)as[packet|]eqn:At.
 - exists packet;split;[rewrite nth_error_map,At;reflexivity|exact(Calls key packet At)].
 - apply nth_error_None in At;lia.
Qed.
End Program.
End SourcePromiseAcceptedDelivered.
